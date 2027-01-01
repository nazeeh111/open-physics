"""Sharp change in the entangled fraction of a matching, without a Gibbs law.

A common scale and aggregate bounds on the deviations of warm pairs are
essential. Arbitrary pair states at both endpoints are allowed. See
docs/pair-change.md for the normalization and the attaining sequences.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json

from . import copper_series
from .geometry import down,up
from .spectra import _MISSING,_keys,bounds,number,require_report,same_json


Z=Q(0)
ONE=Q(1)
QTR=Q(1,4)
CAP=Q(3,4)
PRECISION=10**10


def required_spread(x,y):
    """Infimum of the excess mean purity for fraction x warm entangled.

    The warm mean is y = -<S.S>. Values at the boundary x>0, y<=1/4
    are infima only. Entanglement needs strictly more excess purity.
    """
    if not (Z<=x<=1 and Z<=y<=CAP):
        raise ValueError("require a fraction and a physical nonnegative mean")
    if y>=QTR:
        return Z
    if x<=4*y:
        return x*(1-4*y)**2/(12*(1-x))
    return (x-16*y*y)/12


def possible_warm(y,b):
    """Supremum entangled weight at fixed mean y and excess budget b."""
    if not Z<=y<=CAP or b<0:
        raise ValueError("invalid mean or budget")
    if y>QTR:
        return ONE
    if not b:
        return Z
    if 3*b<=y*(1-4*y):
        return 12*b/(12*b+(1-4*y)**2)
    return min(ONE,12*b+16*y*y)


def _positive_polynomial(a,b,c,d,lo,hi):
    """Test a t^3 + b t^2 + c t + d >= 0 everywhere on [lo,hi]."""
    def value(t):
        return ((a*t+b)*t+c)*t+d
    if value(lo)<0 or value(hi)<0:
        return False
    if not a:
        return not (b>0 and lo<-c/(2*b)<hi and 4*b*d<c*c)
    if a<0:
        return _positive_polynomial(-a,b,-c,d,-hi,-lo)
    disc=b*b-3*a*c
    if disc<=0:
        return True
    # The only interior minimum can be (-b+sqrt(disc))/(3a).
    left,right=3*a*lo+b,3*a*hi+b
    if (left>=0 and left*left>=disc) or right<=0 or right*right<=disc:
        return True
    v=2*b**3-9*a*b*c+27*a*a*d
    return v>=0 and v*v>=4*disc**3


def _pieces(lo,hi,point):
    if lo<point<hi:
        return ((lo,point),(point,hi))
    return ((lo,hi),)


def _certify(target,low,high,lc,hw,anchor,A,R):
    """Test a proposed switch fraction against all gains, exactly.

    A and R are the absolute and relative *squared* allowances. The
    warm excess B is bounded by A+4 R y^2/3. x is cold minus target.
    """
    if target>2*max(anchor,lc*low,QTR)-Q(1,2):
        return False
    if hw*high>QTR:
        return False
    if not (A or R):
        return True
    if hw*high==QTR:
        return False
    kink=max(QTR,anchor)/lc
    for u,v in _pieces(low,high,kink):
        if v<=kink:
            k,d=Z,2*max(anchor,QTR)-Q(1,2)-target
        else:
            k,d=2*lc,-Q(1,2)-target
        # x=k*s+d, y=hw*s. Split at x=4y. The expressions below are
        # 12*(required_spread(x,y)-B) times 1-x or 1 respectively.
        cuts=_pieces(u,v,-d/(k-4*hw)) if k!=4*hw else ((u,v),)
        for l,h in cuts:
            if (k-4*hw)*(l+h)+2*d<=0:
                a=16*k*hw*hw*(1+R)
                b=16*hw*hw*(d-R*(1-d))-8*k*hw
                c=k*(1+12*A)-8*d*hw
                constant=d-12*A*(1-d)
            else:
                a,b,c,constant=Z,-16*hw*hw*(1+R),k,d-12*A
            if not _positive_polynomial(a,b,c,constant,l,h):
                return False
    return True


def _bracket(condition,ceiling=PRECISION):
    lo,hi=0,ceiling
    if condition(Q(hi,PRECISION)):
        return [Q(hi,PRECISION)]*2
    while hi-lo>1:
        mid=(hi+lo)//2
        if condition(Q(mid,PRECISION)):
            lo=mid
        else:
            hi=mid
    return [Q(lo,PRECISION),Q(hi,PRECISION)]


def sensitivity(rows,anchor,absolute,relative,drift=Z,uniform=False):
    """First and last rows are compared. Intermediate rows cap the gain."""
    if (len(rows)<2 or type(uniform) is not bool or
        not all(type(v) is Q for v in (anchor,absolute,relative,drift)) or
        not Z<=anchor<=CAP or min(absolute,relative,drift)<0 or drift>=1 or
        not all(type(l) is Q and type(h) is Q and 0<l<=h for l,h in rows)):
        raise ValueError("use positive bands and nonnegative allowances, drift below one")
    lc,hc=rows[0]
    lw,hw=rows[-1]
    low=anchor/hc
    high=CAP/max([l for l,h in rows[:-1]]+[(1-drift)*lw])
    hw*=1+drift
    result=dict(scale_lower=down(low,12),scale_upper=up(high,12),
                cold_anchor=str(anchor),absolute_rms=str(absolute),
                relative_rms=str(relative),warm_gain_drift=str(drift),
                identical_warm_pairs=uniform)
    if low>high:
        return dict(result,status="inconsistent",infimum=None)
    v=min(CAP,hw*high)
    floor=2*max(QTR,anchor,lc*low)-Q(1,2)
    A,R=absolute**2,relative**2
    budget=A+4*R*v*v/3
    warm=possible_warm(v,budget)
    if uniform:
        warm=ONE if v>QTR or budget>required_spread(ONE,v) else Z
        some=not warm and floor>0
        left=right=max(Z,floor-warm)
    else:
        def ok(target):
            return _certify(target,low,high,lc,hw,anchor,A,R)
        some=floor>0 and ok(Z)
        if some and not (A or R):
            left=right=floor
        elif some:
            left,right=_bracket(ok)
        else:
            left=right=Z
    return dict(result,status="change required" if some else "no loss compatible",
        warm_mean_ceiling=up(v,12),warm_excess_budget_ceiling=up(budget,12),
        cold_fraction_floor=down(floor,12),warm_fraction_supremum=up(warm,12),
        infimum=[down(left,10),up(right,10)],
        interpretation="The infimum is for matched sampling weight entangled at the first row and separable at the last. A zero infimum can coexist with strict change.")


def threshold(rows,anchor,drift=Z,*,relative=False,uniform=False):
    """Enclose the RMS allowance at which the no-change alternative opens."""
    base=sensitivity(rows,anchor,Z,Z,drift,uniform)
    if base["status"]!="change required":
        return None
    lc,hc=rows[0]
    lw,hw=rows[-1]
    low=anchor/hc
    high=CAP/max([l for l,h in rows[:-1]]+[(1-drift)*lw])
    hw*=1+drift
    def check(d):
        A,R=(Z,d*d) if relative else (d*d,Z)
        if uniform:
            y=hw*high
            return A+4*R*y*y/3<=required_spread(ONE,y)
        return _certify(Z,low,high,lc,hw,anchor,A,R)
    # At the largest gain an allowance above this ceiling admits
    # all pairs entangled with the same mean.
    end=PRECISION if not relative else PRECISION*(1+int(1/(hw*high)))
    lo,hi=_bracket(check,end)
    return [down(lo,10),up(hi,10)]


def tensor_ratio(classes):
    """Maximize the resolved tensor departure over simultaneous boxes.

    Each tuple is (normalized weight, nine intervals in row-major order).
    All entries share one unknown positive gain. This is an upper bound
    for class means only. Variations WITHIN a class need a separate debit.
    """
    if (not 1<=len(classes)<=5 or sum(w for w,_ in classes)!=1 or
        not all(type(w) is Q and w>0 and len(box)==9 and
                all(type(l) is Q and type(h) is Q and l<=h for l,h in box)
                for w,box in classes)):
        raise ValueError("one to five weighted classes with real 3 by 3 tensor boxes required")
    diagonal=[]
    square=Z
    for w,box in classes:
        for j,(l,h) in enumerate(box):
            if j%4==0:
                diagonal.append((w,(l,h) if l!=h else (l,)))
            else:
                square+=w*max(l*l,h*h)
    if sum(w*v[-1] for w,v in diagonal)>=0:
        raise ValueError("tensor calibration needs a strictly negative mean trace")
    peak=Z
    for values in product(*(v for w,v in diagonal)):
        tr=sum(w*d for (w,v),d in zip(diagonal,values))
        q=square+sum(w*d*d for (w,v),d in zip(diagonal,values))
        peak=max(peak,3*q/(tr*tr)-1)
    return peak


def tensor_report(data,supplied=_MISSING):
    """A prospective polarized-measurement error budget, class by class."""
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","source","kind","normalization","assumptions",
                "classes","unresolved_relative_rms","single_site_absolute_rms"))
    if (data["schema"]!="qr-tensor/1" or data["kind"] not in ("measurement","fit","design","simulation")
        or data["normalization"]!="pauli-correlation-tensors-one-positive-scale"
        or type(data["classes"]) is not list
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare simultaneous tensor intervals in the same physical spin frame")
    unseen=number(data["unresolved_relative_rms"])
    single=number(data["single_site_absolute_rms"])
    if min(unseen,single)<0:
        raise ValueError("unresolved and single-site terms need nonnegative bounds")
    classes=[]
    for row in data["classes"]:
        _keys(row,("weight","tensor"))
        if type(row["tensor"]) is not list:
            raise ValueError("supply one row-major tensor per class")
        classes.append((number(row["weight"]),tuple(map(bounds,row["tensor"]))))
    v=tensor_ratio(classes)
    from .extent import sqrt_ceiling
    out=dict(source=data["source"],assumptions=data["assumptions"],kind=data["kind"],
        resolved_relative_squared_upper=str(v),unresolved_relative_rms=str(unseen),
        relative_rms=up(sqrt_ceiling(v+unseen**2,12),12),absolute_rms=up(single,12),
        scope="Upper allowances for qr-pair-change/1. Use with the same samples, frames and weights. The tensor boxes alone cannot bound variation within classes.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("tensor allowance mismatch")
    return out


def change_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","normalization","absolute_rms","relative_rms",
                "warm_gain_drift","cold_anchor","identical_warm_pairs",
                "temperature_windows_K","reported_magnitudes"))
    if (data["schema"]!="qr-pair-change/1" or data["kind"] not in ("measurement","fit","design","simulation")
        or data["normalization"]!="matched-negative-dot-and-warm-excess-purity"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))
        or type(data["temperature_windows_K"]) is not list or type(data["reported_magnitudes"]) is not list):
        raise ValueError("declare matched spin pairs and the calibration and spread assumptions")
    temps=[bounds(x) for x in data["temperature_windows_K"]]
    rows=[bounds(v) for v in data["reported_magnitudes"]]
    if (len(rows)<2 or len(temps)!=len(rows) or temps[0][0]<0
        or any(t[1]>=u[0] for t,u in zip(temps,temps[1:]))):
        raise ValueError("use ordered distinct temperature bands and their magnitude intervals")
    anchor=number(data["cold_anchor"])
    drift=number(data["warm_gain_drift"])
    same=data["identical_warm_pairs"]
    out=sensitivity(rows,anchor,number(data["absolute_rms"]),number(data["relative_rms"]),drift,same)
    out.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
        temperature_windows_K=data["temperature_windows_K"],
        absolute_only_boundary=threshold(rows,anchor,drift,uniform=same),
        relative_only_boundary=threshold(rows,anchor,drift,relative=True,uniform=same),
        scope="No thermal model. The boundaries set the other allowance to zero. No positive floor follows from the table alone.",
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("pair change report mismatch")
    return out


def example(folder):
    spec=copper_series.example(folder)
    return dict(schema="qr-pair-change/1",kind="design",
        normalization="matched-negative-dot-and-warm-excess-purity",
        source="Pinned CopperNitrate_SdotS.dat, revision "+copper_series.SOURCE["commit"]+
               ". Two listed errors and a separate absolute first-row floor. The tensor bound is a design target.",
        assumptions="A fixed matching of physical spin-half pairs with the same sampling weights across rows. Common gain. A cold magnitude of at least 0.50 needs a 0.40 total error cap on the Xu fit. The assumed warm excess purity is at most four thirds of the squared product of 0.02 and the warm mean magnitude. This has not been measured here.",
        reported_magnitudes=spec["reported_magnitudes"],
        temperature_windows_K=spec["temperature_windows_K"],cold_anchor="0.50",
        warm_gain_drift="0",absolute_rms="0",relative_rms="0.02",identical_warm_pairs=False)


def decrease(rows,anchor,exceptions=Z,drift=Z):
    """A different observable. Only the nonexceptional warm pairs require
    C <= singlet probability. Common spin rotation invariance suffices.
    """
    if (type(exceptions) is not Q or not Z<=exceptions<=ONE):
        raise ValueError("supply a sampling weight between zero and one")
    inp=sensitivity(rows,anchor,Z,Z,drift,True)
    if inp["status"]=="inconsistent":
        return dict(status="inconsistent")
    lc,hc=rows[0]
    lw,hw=rows[-1]
    hi=CAP/max([a for a,b in rows[:-1]]+[(1-drift)*lw])
    lo=anchor/hc
    hw*=1+drift
    def loss(s):
        c=2*max(lc*s,anchor,QTR)-Q(1,2)
        u=min(ONE,QTR+s*hw+exceptions)
        return c-u
    points={lo,hi}
    for knot in (max(anchor,QTR)/lc,(CAP-exceptions)/hw):
        if lo<=knot<=hi:
            points.add(knot)
    best,gain=min((loss(s),s) for s in points)
    return dict(status="decrease required" if best>0 else "no decrease compatible",
        mean_concurrence_decrease_floor=down(best,12),strict_decrease_weight_floor=down(max(Z,best),12),
        limiting_gain=str(gain),warm_exception_weight=str(exceptions),warm_gain_drift=str(drift),
        exact_mean_infimum=str(best),
        scope="Each nonexceptional warm pair must have concurrence at most its singlet probability. No equality of pairs needed. A decrease need not reach zero.")


def _alternative(rows):
    """Two populations with unchanged entangled identities, all rows fitted."""
    scale=CAP/max(l for l,h in rows)
    cold=rows[0][0]*scale
    warm=rows[-1][1]*scale
    x=2*cold-2*QTR
    y=QTR+Q(1,10**7)
    z=(warm-x*y)/(1-x)
    cost=4*(x*(warm-y)**2+(1-x)*(warm-z)**2)/3
    if not Z<=z<QTR<y<=CAP or not Z<x<1 or not cost<Q(".0213")**2:
        raise ArithmeticError("no-loss example requires the pinned copper bands")
    return dict(gain=str(scale),warm_excess_purity=up(cost,12),
        common_entangled_fraction=str(x),cold_magnitudes=[str(CAP),str(QTR)],
        middle_magnitudes=[str(scale*l) for l,h in rows[1:-1]],warm_magnitudes=[str(y),str(z)],
        construction="Werner pairs with the given negative dots. Only the first population is entangled at each endpoint. Both populations use the same intermediate values.")


def study(folder):
    _,rows,_,_=copper_series.table(folder)
    anchor=Q(1,2)
    groups=[]
    for uniform in (False,True):
        for drift in (Z,Q(".005"),Q(".01"),Q(".013")):
            vals=tuple(map(Q,("0",".003",".005",".01",".015",".02",".0213",".03",".04",".05",".06",".07",".075",".08",".1",".15",".16")))
            groups.append(dict(uniform=uniform,drift=str(drift),
                thresholds=[threshold(rows,anchor,drift,relative=r,uniform=uniform) for r in (False,True)],
                cases=[sensitivity(rows,anchor,Z if r else v,v if r else Z,drift,uniform)
                       for r in (False,True) for v in vals]))
    return dict(kind="conditional design with an absolute cold floor and an unmeasured warm allowance",
        groups=groups,no_loss_example=_alternative(rows),unanchored=sensitivity(rows,Z,Z,Z),
        decrease=[decrease(rows,anchor,Q(e),Q(d)) for e in ("0",".02",".05",".083",".10")
                  for d in ("0",".01",".05",".10",".25",".50")])
