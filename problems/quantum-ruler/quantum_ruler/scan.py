"""Point samples of a resolution-broadened spectrum, without a line-shape fit.

A log-convexity test locates contradictions. A separate weighted inequality
lower-bounds thermally filtered mass. A single sample on the low-energy
side controls arbitrarily large elastic or quasielastic contributions.
See docs/scan.md and paper/scan.tex for the observation model.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil

from .directions import inverse, sensor
from .geometry import down, up
from .spectra import (_MISSING, _keys, bounds, number, require_report, same_json,
                      thermal_floor)

ONE = Q(1)
# Bounds on 1/sqrt(2 pi). See tests/test_scan.py for integer checks.
C0, C1 = Q(".3989422804"), Q(".3989422805")
PREC = 1 << 100
STEPS = 36
POWER = 1 << STEPS
SCHEMA = "qr-scan/1"
UNITS = "per-spin-signed-transfer-Gaussian-density-meV"
TRACE = "mean-of-three-orthogonal-axes"
AXIS = "fixed-axis-or-convex-average"


def _decay(n, d, upper):
    """Enclose exp(-n/d) times PREC by directed integer squaring.

    Start with 1-u <= exp(-u) <= 1/(1+u), u=n/(d*POWER).
    A zero lower bound is safe on the discarded upper tail.
    """
    if n < 0 or d <= 0:
        raise ArithmeticError("invalid exponential argument")
    if not n:
        return PREC
    if n >= 64*d:
        # e^64 > 2^90. The upper entry 2^-90 can be used directly.
        return (PREC >> 90) if upper else 0
    b = d*POWER
    if upper:
        v = (PREC*b+b+n-1)//(b+n)
        for _ in range(STEPS):
            v = (v*v+PREC-1) >> 100
    else:
        v = PREC*(b-n)//b
        for _ in range(STEPS):
            v = (v*v) >> 100
    return v


def decay(x, upper=True):
    return Q(_decay(x.numerator,x.denominator,upper),PREC)


def _exp_up(x):
    if abs(x)>60:
        raise ValueError("reduce the proposed supporting slope")
    return 1/decay(x,False) if x>0 else decay(-x)


def gaussian(dx, sigma, upper=True):
    if sigma<=0:
        raise ValueError("positive Gaussian standard deviation required")
    return (C1 if upper else C0)*decay(dx*dx/(2*sigma*sigma),upper)/sigma


def _ceiling(distance, lo, hi):
    """Upper bound on a normalized Gaussian at least distance away."""
    return gaussian(distance,min(hi,max(lo,distance)))


def _triple(v, low, test, radius):
    """Lower bound on violation, in reported intensity units."""
    i,j,k,slope=test
    x,_,a=v[i]
    y,b,_=v[j]
    z,_,c=v[k]
    if not x<y<z:
        raise ValueError("triples must be in strictly increasing energy order")
    if min(y-x,z-y)<=2*radius:
        return Q(0)
    # Ordered abscissae may vary independently by radius. The largest
    # t=(z-y)/(z-x) occurs at z+, y-, x+, and the smallest at z-, y+, x-.
    left=max(0,b)*decay((y-x+2*radius)*(z-y+2*radius)/(2*low*low),False)
    def bound(h):
        l=max(0,a)*_exp_up(h*(x-y)+2*radius*abs(h))
        r=max(0,c)*_exp_up(h*(z-y)+2*radius*abs(h))
        return max(t*l+(1-t)*r for t in
                   ((z-y-2*radius)/(z-x),(z-y+2*radius)/(z-x)))
    return left-min(bound(slope),bound(Q(0)))


@lru_cache(maxsize=32)
def separator(points,sigma):
    """Upper bound a signed sum of unnormalized Gaussians on the real line.

    Each tail is controlled by a negative outermost term. In the finite
    interval we check endpoint values with an interpolation remainder.
    """
    if (not 3<=len(points)<=32 or not sigma>0 or min(w for x,w in points)>=0 or
        points[0][1]>=0 or points[-1][1]>=0 or not any(w>0 for x,w in points)):
        raise ValueError("signed response test needs two negative exterior weights")
    start=points[0][0]-sigma
    stop=points[-1][0]+sigma
    for i,z in ((0,start),(-1,stop)):
        anchor,negative=points[i]
        ratio=sum(w*decay(((x-z)**2-(anchor-z)**2)/(2*sigma**2))
                  for x,w in points if w>0)
        if ratio+negative>0:
            raise ValueError("the proposed test does not cover the tails")
    count=ceil(800*(stop-start)/sigma)
    if count*len(points)>250000:
        raise ValueError("choose a shorter signed response test")
    step=(stop-start)/count
    mesh=[0]*(count+1)
    for x,w in points:
        shift=(x-start)/step
        scale=step*step/(2*sigma**2)
        a,b=shift.numerator,shift.denominator
        denom=scale.denominator*b*b
        weight=ceil(PREC*w)
        for k in range(count+1):
            exponent=(k*b-a)**2*scale.numerator
            # For a negative weight round the Gaussian down.
            mesh[k]+=weight*_decay(exponent,denom,w>0)
    error=sum(abs(w) for x,w in points)*step*step/(8*sigma*sigma)
    cap=Q(max(mesh),PREC**2)+error
    if cap>=0:
        raise ValueError("response test has no negative envelope")
    return count,up(cap,12)


@lru_cache(maxsize=32)
def peak(points, sigma, radius=Q(0)):
    """Certified all-real-line ceiling for a nonnegative sum of Gaussians.

    Uniform mesh with a second derivative remainder, then contraction of the
    sup norm under further Gaussian convolution. The same column width must
    govern all samples of a given transition. Different columns may differ.
    """
    if not points or any(w<=0 for _,w in points) or sigma<=0:
        raise ValueError("positive weights and positive resolution required")
    step=sigma/120
    start=min(x for x,w in points)
    count=ceil((max(x for x,w in points)-start)/step)
    if len(points)*(count+1)>250000:
        raise ValueError("use a more localized test or split the score")
    # Each Gaussian is decreasing outside the interval of centers.
    mesh=[0]*(count+1)
    tail=PREC >> 90
    for x,w in points:
        coeff=ceil(PREC*C1*w/sigma)
        shift=(x-start)/step
        slack=radius/step
        a,b=shift.numerator*slack.denominator,shift.denominator*slack.denominator
        slack_units=slack.numerator*shift.denominator
        denom=2*120**2*b*b
        for k in range(count+1):
            n=max(0,abs(k*b-a)-slack_units)**2
            val=tail if n>=64*denom else _decay(n,denom,True)
            mesh[k]+=coeff*val
    node=Q(max(mesh),PREC**2)
    curvature=C1*sum(w for x,w in points)*step*step/(8*sigma**3)
    return node+curvature, node, curvature, count


@lru_cache(maxsize=128)
def envelope(points, guard, lo, hi, bias, cuts, temperature, radius):
    """Give scale L such that the signed kernel is <= tanh^2/L pointwise."""
    xg,wg=guard
    a,b,c=cuts
    if not 0<a<b<c or bias<0 or temperature<=0 or not 0<lo<=hi:
        raise ValueError("check the positive ordered cuts, resolution, temperature and bias")
    left=tuple((x-radius,w) for x,w in points)
    if radius<0 or not 0<wg or any(x<=max(xg+radius,c+bias) for x,w in left):
        raise ValueError("guard needs a lower center and adequate separation")
    # The positive-to-guard ratio increases with z for every allowed
    # coordinate pair. At z=a+bias the farthest endpoint of the guard
    # interval can be either one, including when it straddles that z.
    edge=a+bias
    far=abs(xg-edge)+radius
    def ratio(x):
        diff=(x-edge)**2-far**2
        if diff>=0:
            return decay(diff/(2*hi*hi))
        return _exp_up(-diff/(2*lo*lo))
    needed=sum(w*ratio(x) for x,w in left)
    if needed>wg:
        raise ValueError("guard weight insufficient for the allowed elastic leakage")
    mid1,mid2=[sum(w*_ceiling(x-z-bias,lo,hi) for x,w in left) for z in (b,c)]
    full,node,remainder,count=peak(points,lo,radius)
    rates=tuple(thermal_floor(e,temperature)/cap for e,cap in zip(cuts,(mid1,mid2,full)))
    return min(rates),dict(guard_required_upper=up(needed,10),middle_upper=[up(mid1,9),up(mid2,9)],
                           mesh_intervals=count,grid_ceiling=up(node,10),
                           interpolation_debit=up(remainder,10),peak_upper=up(full,10),
                           thermal_per_kernel_lower=[down(r,10) for r in rates])


def _array(row,n):
    if not isinstance(row,list) or len(row)!=n:
        raise ValueError("unexpected number of columns")
    return row


def _read(data):
    _keys(data,("schema","kind","source","assumptions","normalization","response",
                "temperature_max_K","gain_lower","sigma_meV","center_error_meV",
                "bad_rows","samples","triples","weights","guard","cuts_meV",
                "sample_error_meV","separators"))
    if (data["schema"]!=SCHEMA or data["normalization"]!=UNITS or
        data["response"] not in (TRACE,AXIS) or
        data["kind"] not in ("measurement","fit","simulation","design") or
        not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("identify the spin response, source, assumptions and units")
    if (type(data["bad_rows"]) is not int or data["bad_rows"] not in (0,1) or
        not all(isinstance(data[k],list) for k in ("samples","triples","weights")) or
        not 2<=len(data["samples"])<=500 or len(data["triples"])>3000):
        raise ValueError("use a bounded set of rows with zero or one possible exception")
    samples={}
    for row in data["samples"]:
        i,x,l,h=_array(row,4)
        if type(i) is not int or i<1 or i in samples or number(l)>number(h):
            raise ValueError("unique positive row indices and ordered intervals required")
        samples[i]=(number(x),number(l),number(h))

    def row_id(i):
        if type(i) is not int or i not in samples:
            raise ValueError("reference to an unknown row")
        return i

    triples=[]
    for t in data["triples"]:
        i,j,k,b=_array(t,4)
        triples.append((row_id(i),row_id(j),row_id(k),number(b)))
    filters=[]
    if type(data["separators"]) is not list or len(data["separators"])>10:
        raise ValueError("up to ten signed resolution tests")
    for r in data["separators"]:
        _keys(r,("sigma_meV","coefficients"))
        sig=number(r["sigma_meV"])
        if sig<=0 or type(r["coefficients"]) is not list:
            raise ValueError("positive test width and coefficients required")
        terms={}
        for item in r["coefficients"]:
            i,c=_array(item,2)
            if row_id(i) in terms or number(c)==0:
                raise ValueError("use each row once with a nonzero coefficient")
            terms[i]=number(c)
        if not 3<=len(terms)<=32:
            raise ValueError("use 3 to 32 signed coefficients")
        filters.append((sig,terms))
    positive={}
    for row in data["weights"]:
        j,w=_array(row,2)
        if row_id(j) in positive or number(w)<=0:
            raise ValueError("use each positive weight once")
        positive[j]=number(w)
    j,w=_array(data["guard"],2)
    if row_id(j) in positive or not positive or number(w)<=0:
        raise ValueError("identify a separate low-side guard sample")
    lo,hi=bounds(data["sigma_meV"])
    bias=number(data["center_error_meV"])
    radius=number(data["sample_error_meV"])
    temp=number(data["temperature_max_K"])
    gain=number(data["gain_lower"])
    cuts=tuple(map(number,_array(data["cuts_meV"],3)))
    if min(temp,lo)<=0 or min(bias,gain,radius)<0 or not 0<cuts[0]<cuts[1]<cuts[2]:
        raise ValueError("unphysical resolution, temperature, gain, bias or cuts")
    return samples,triples,positive,j,number(w),lo,hi,bias,temp,gain,cuts,radius,filters


def report(data,supplied=_MISSING):
    """Do not use a spectral witness when a tested contradiction survives."""
    if supplied is not _MISSING:
        require_report(supplied)
    v,triples,w,j,wg,lo,hi,bias,temp,gain,cuts,radius,filters=_read(data)
    issues=[dict(rows=[i],reason="negative upper endpoint") for i,(_,_,h) in v.items() if h<0]
    for t in triples:
        d=_triple(v,lo,t,radius)
        if d>0:
            issues.append(dict(rows=list(t[:3]),reason="resolution",margin_lower=down(d,10)))
    for sig,terms in filters:
        # These optional sharper certificates use exact coordinates only.
        if radius or sig>lo:
            continue
        points=tuple(sorted((v[i][0],c) for i,c in terms.items()))
        count,cap=separator(points,sig)
        margin=sum(c*v[i][1 if c>0 else 2] for i,c in terms.items())
        if margin>0:
            issues.append(dict(rows=sorted(terms),reason="signed resolution test",
                               margin_lower=down(margin,10),mesh_intervals=count,
                               interior_ceiling=cap))
    # No contradiction means that ANY one row may still be wrong under
    # the one-exception contract. A pass never establishes feasibility.
    candidates=set(v) if data['bad_rows'] else set()
    for item in issues:
        candidates.intersection_update(item["rows"])
    out=dict(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
             input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
             contradictions=issues,possible_exceptions=sorted(candidates),
             response=data["response"],gain_lower=str(gain),status="open")
    if issues and not candidates:
        out.update(status="incompatible",reason="The allowed number of suspect rows cannot hit every contradiction.")
    elif candidates.intersection(set(w)|{j}):
        out.update(reason="A possible bad row carries nonzero weight in this test.")
    else:
        points=tuple((v[i][0],weight) for i,weight in sorted(w.items()))
        scale,proof=envelope(points,(v[j][0],wg),lo,hi,bias,cuts,temp,radius)
        score=sum(q*v[i][1] for i,q in w.items())-wg*v[j][2]
        unit=4*scale*max(0,score)
        fisher=unit*gain
        trace=data["response"]==TRACE
        # The three-axis threshold for factors of size at most three is
        # exactly two. For one axis, use the general depth witness.
        depth=inverse(fisher,sensor("trace" if trace else "one"))
        out.update(status="conditional" if depth>1 else "open",certificate=proof,
                   signed_score_lower=down(score,10),fisher_per_gain_lower=down(unit,10),
                   exact_slope=str(unit),
                   gain_to_exceed_two=up(2/unit,10) if unit else None,
                   fisher_lower=down(fisher,10),depth_lower=depth,
                   four_spin_factor_forced=depth>=4)
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("scan certificate mismatch")
    return out
