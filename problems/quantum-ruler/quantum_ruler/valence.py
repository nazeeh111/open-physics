"""Spin structure from reported joint singlet probabilities on a Ge square.

There are three levels of assumptions: setting-dependent preparation,
a common state, and a common state with consistent singlet axes. None
of the probability limits in the archive is a confidence statement.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from . import cover
from .geometry import DATA, down, up
from .spectra import _MISSING, _keys, bounds, number, require_report, same_json
from .tags import _penalty

OBS=json.loads((DATA/"valence.json").read_text())
ZERO=Q(0)
ONE=Q(1)


def _clip(x):
    return max(ZERO,min(x,ONE))


def _unit(interval):
    l,h=interval
    if not (type(l) is Q and type(h) is Q and 0<=l<=h<=1):
        raise ValueError("use ordered probability bounds in [0,1]")
    return l,h


def correct(pair,false_positive,false_negative,operator,drift):
    """Invert a two-sided effect envelope. Operator error is paid before inversion."""
    l,h=_unit(pair)
    if any(type(t) is not Q or t<0 or t>1 for t in (false_positive,false_negative,operator,drift)):
        raise ValueError("channel and drift limits must be probabilities")
    if max(false_positive,false_negative)>=1:
        raise ValueError("false classification limits must be smaller than one")
    return (_clip((l-operator-false_positive)/(1-false_positive)-drift),
            _clip((h+operator)/(1-false_negative)+drift))


def _bounds(l,h):
    return [down(l,10),up(h,10)]


def _inside(x,l,h):
    return min(h,max(l,x))


def _maxcross(a,b,c,d,numerator):
    # Maximize k sqrt(xy)-x-y over a rectangle. Used for k = 1 and 4.
    # For k=1 an optimizer meets a lower edge. For k=4, an upper edge.
    if numerator==1:
        return _inside(c/4,a,b),_inside(a/4,c,d)
    if numerator==4:
        return _inside(4*d,a,b),_inside(4*b,c,d)
    raise ValueError("unsupported cross term")


def _aligned(a,b,c,d):
    """Consistent axes. Both targets are ordinary products of singlets."""
    p,q=_maxcross(a,b,c,d,1)
    # Minimum squared norm of the projection onto their two-dimensional span.
    if p+q>Q(3,4) and (p+q-Q(3,4))**2>p*q:
        return None
    min_spin0=max(ZERO,Q(4,3)*(p+q-cover._root(p*q)[1]))
    top=cover._root(b*d)[1]
    max_spin0=min(ONE,Q(4,3)*(b+d+top))
    lo_s=_clip(a+c-Q(1,2))
    hi_s=_clip((b+d+2*top)/3)
    hi_d=_clip(min(Q(3,2)-a-c,b+d+2*top))
    lo_d=_clip(max(ZERO,a+d-2*cover._root(a*d)[1] if a>d else ZERO,
                    c+b-2*cover._root(c*b)[1] if c>b else ZERO))
    x,y=_maxcross(a,b,c,d,4)
    best=_clip((4*cover._root(x*y)[1]-x-y)/3)
    if best<max(ZERO,a+c-1) or min_spin0>max_spin0 or lo_s>hi_s or lo_d>hi_d:
        raise ArithmeticError("invalid projector bounds")
    # P_x-P_y is supported on the two singlets and changes sign under
    # a one-site rotation. An ideal equal-exchange dwell also bounds
    # its average by the window's phasor magnitude times the coherence.
    contrast=max(ZERO,a-d,c-b)
    rotation=cover._root(Q(4,3)*contrast**2)[0]
    # Maximize s*d at fixed L, then over a conservative range of L.
    # For L >= 3/4 use total spin-zero mass 1; for smaller L the
    # unconstrained optimum gives L^2/3. The global maximum is at L=1.
    lower,upper=a+c,b+d
    edge=_inside(ONE,lower,upper)
    sd=edge*edge/3 if edge<Q(3,4) else (edge-Q(1,2))*(Q(3,2)-edge)
    phasor=cover._root(contrast**2/(3*sd))[0] if sd else ZERO
    if max(rotation,phasor)>1:
        raise ArithmeticError("inconsistent coherence bounds")
    return dict(total_spin_zero=_bounds(min_spin0,max_spin0),
                outside_spin_zero_lower=down(1-max_spin0,10),
                symmetric_rvb=_bounds(lo_s,hi_s),diagonal_singlets=_bounds(lo_d,hi_d),
                contrast_lower=down(contrast,10),quarter_turn_distance_lower=down(rotation,10),
                phase_window_required_for_equal_exchange=down(phasor,10),
                exported_concurrence_upper=up(best,10))


def export_pair(horizontal,vertical,*,aligned):
    """Forget the matching and the retained edge after aligning and twirling."""
    if type(aligned) is not bool:
        raise ValueError("specify whether common axes are available")
    a,b=_unit(horizontal)
    c,d=_unit(vertical)
    if aligned:
        extra=_aligned(a,b,c,d)
        if extra is None:
            return dict(status="inconsistent",scope="two aligned projections on one reduced state")
    else:
        extra=None
    low=max(ZERO,a+c-1)
    high=min(ONE,(b+d)/2)
    if extra:
        high=min(high,Q(extra["exported_concurrence_upper"]))
    return dict(status="bounded",horizontal=[str(a),str(b)],vertical=[str(c),str(d)],
                concurrence=_bounds(low,high),aligned=extra,
                scope="common state and common axes" if aligned else "two potentially different prepared ensembles")


def compare(first,second,*,aligned):
    a=export_pair(*first,aligned=aligned)
    b=export_pair(*second,aligned=aligned)
    out=dict(before=a,after=b)
    if any(k["status"]=="inconsistent" for k in (a,b)):
        return dict(**out,status="inconsistent",decrease_lower=None)
    change=Q(a["concurrence"][0])-Q(b["concurrence"][1])
    return dict(**out,status="decrease" if change>0 else "unresolved",decrease_lower=down(change,10))


def _pair(row,method,risk):
    keys=("false_positive","false_negative","operator_error","drift")
    if method=="counts":
        _keys(row,(*keys,"joint","trials"))
        n,m=row["trials"],row["joint"]
        if type(n) is not int or type(m) is not int or not 0<=m<=n or n<1:
            raise ValueError("use integer counts and positive trial totals")
        padding=_penalty(n,risk/8)/2
        interval=(_clip(Q(m,n)-padding),_clip(Q(m,n)+padding))
    else:
        _keys(row,(*keys,"probability"))
        interval=bounds(row["probability"])
    return correct(interval,*(number(row[k]) for k in keys))


def transfer_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","sites","normalization","model",
                "method","before","after"),("family_risk",))
    method=data["method"]
    if (data["schema"]!="qr-transfer/1" or data["kind"] not in ("summary","fit","measurement","design","simulation")
        or data["normalization"]!="two-joint-singlet-tests-per-setting"
        or data["model"] not in ("separate-ensembles","common-aligned") or method not in ("counts","intervals")
        or not isinstance(data["sites"],list) or len(data["sites"])!=4
        or not all(type(s) is str and s.strip()==s and s for s in (data["source"],data["assumptions"],*data["sites"]))
        or len(set(data["sites"]))!=4):
        raise ValueError("specify the four-site readout model and both preparations")
    risk=number(data["family_risk"]) if "family_risk" in data else None
    if (method=="counts")!=(risk is not None) or risk is not None and not 0<risk<1:
        raise ValueError("give a family risk only for count data")
    rows=[]
    for name in ("before","after"):
        s=data[name]
        _keys(s,("horizontal","vertical"))
        rows.append(tuple(_pair(s[k],method,risk) for k in ("horizontal","vertical")))
    result=compare(*rows,aligned=data["model"]=="common-aligned")
    result.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
                  sites=data["sites"],model=data["model"],family_risk=None if risk is None else str(risk),
                  scope="Concurrence of an exported and twirled random edge. No test for absence of genuine four-site entanglement.",
                  input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("pair export report mismatch")
    return result


def _window(row,e):
    return tuple((_clip(Q(v)-e),_clip(Q(v)+e)) for v in row["values"])


def _nonpositive(a,b,r):
    """Exact sign of a + b sqrt(r) for r >= 0."""
    if a<=0:
        return b<=0 or b*b*r<=a*a
    return b<0 and b*b*r>=a*a


def minimum_drift(first,second,cap):
    """Distance of two caps cut from the Bloch ball of aligned X and Y."""
    if any(type(v) is not Q or not ZERO<=v<=ONE for v in (first,second,cap)):
        raise ValueError("use probability floors and trace distance in [0,1]")
    p,q=max(first,second),min(first,second)
    if cover._physical(Q(1,2),p,q):
        return dict(compatible=True,method="same state",interval=_bounds(ZERO,ZERO))
    # r=a+sqrt(k) is the largest attainable Y probability at X=p.
    a=(3-2*p)/4
    k=3*p*(1-p)/4
    l,h=(min(ONE,a+x) for x in cover._root(k))
    if _nonpositive(a+q-1,ONE,k):
        allowed=_nonpositive(q-a-cap,-ONE,k)
        return dict(compatible=allowed,method="perpendicular projection",
                    interval=_bounds(_clip(q-h),_clip(q-l)))
    # Both rims. Square only if the left side of the comparison is positive.
    b=q+a*(1-2*q)-cap*cap
    c=1-2*q
    allowed=_nonpositive(b,c,k) or _nonpositive(
        (q-a)**2+k-2*cap**2*(q+(1-2*q)*a)+cap**4,
        2*(a-q)-2*cap**2*(1-2*q),k)
    low=cover._root(q*(1-h))[0]-cover._root((1-q)*h)[1]
    high=cover._root(q*(1-l))[1]-cover._root((1-q)*l)[0]
    return dict(compatible=allowed,method="both rims",interval=_bounds(_clip(low),_clip(high)))


def drift_frontier(p,q,cap=ZERO):
    """How far apart must two biseparable preparations be?

    The two tests refer to known, consistent singlet axes. The probabilities
    are true lower bounds on potentially different readout ensembles.
    """
    if any(type(v) is not Q or not ZERO<=v<=ONE for v in (p,q,cap)):
        raise ValueError("use two probability floors and a trace-distance limit in [0,1]")
    a=_clip((4*p-1)/3)
    b=min(a,_clip(4*(1-q)/3))
    if (1+3*a)/4<p or 1-3*b/4<q:
        raise ArithmeticError("wrong biseparable construction")
    excess=max(ZERO,p+q-Q(5,4))
    minimum_sq=Q(4,3)*excess**2
    if Q(3,4)*(a-b)**2!=minimum_sq:
        raise ArithmeticError("distance does not match the witness")
    required=cover._root(minimum_sq)
    separated=cap**2<minimum_sq
    feasible=minimum_drift(p,q,cap)
    possible=feasible["compatible"]
    certified=max(ZERO,4*(excess-cap*cover._root(Q(3,4))[1]))
    individual=max(ZERO,4*(excess-cap))
    # Exactness is established on the central flat face, which includes
    # both published ramp starts over the full sensitivity range.
    sharp=excess==0 or (4*min(p,q)-1>=8*excess and 4*excess<=1)
    if possible and (individual>certified or certified>1 or (not separated and certified>0)):
        raise ArithmeticError("inconsistent transfer bounds")
    return dict(first_floor=str(p),second_floor=str(q),cap=str(cap),
                minimum_distance=_bounds(*required),minimum_squared=str(minimum_sq),
                horizontal_weights_at_threshold=[str(a),str(b)],
                status="inconsistent" if not possible else "both split possible" if not separated else "both split excluded",
                unrestricted_minimum_distance=feasible,
                genuine_weight_lower_on_equal_mixture=down(certified,10) if possible else None,
                genuine_weight_lower_each=down(individual,10) if possible else None,
                proven_sharp_for_both_weight_bounds=sharp if possible else None,
                scope="Consistent singlet axes. Each input bound is separate. The equal mixture need not have the same weight.")


def sensitivity(error,drift=ZERO):
    if type(error) is not Q or not 0<=error<=1:
        raise ValueError("use a simultaneous absolute probability error in [0,1]")
    x,y,z=[_window(row,error) for row in OBS["preparations"]]
    claims={}
    for name,obs in (("from-x",x),("from-y",y)):
        q=cover.compute(2,2,*[pos[0] for pos in obs])
        rows=[{k:v for k,v in s.items() if k!="certificate"} for s in q["profiles"]]
        p,r=obs[0][0],obs[1][0]
        holonomy=max(ZERO,2*(cover._root(p*r)[0]-cover._root((1-p)*(1-r))[1]))
        claims[name]=dict(profiles=rows,normalized_loop_trace_lower=down(holonomy,10),
            mismatch=drift_frontier(p,r,drift),
            separate=compare(obs,z,aligned=False),aligned=compare(obs,z,aligned=True))
    return dict(error=str(error),**claims)


def study():
    grid=[sensitivity(Q(i,200)) for i in range(31)]
    designs=[]
    for m in range(2,9):
        c=Q(1,2**(m-1))
        b=cover._support(c,Q(1,4),ONE)[1]
        designs.append(dict(sites=2*m,max_overlap=str(c),best_sum=str(1+c),
                        split_sum_cap=up(b,10),maximum_equal_debit=down((1+c-b)/2,10)))
    return dict(source=OBS,kind="sensitivity to printed probability summaries",grid=grid,cycles=designs)
