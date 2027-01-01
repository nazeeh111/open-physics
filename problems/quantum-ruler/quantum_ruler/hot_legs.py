"""A constructive high-temperature certificate of separability of whole legs.

No limit on entanglement inside either leg. The positive cluster expansion
uses a local filter on each complete leg, so it proves separability on
that cut only. See docs/hot-legs.md for the convergence proof.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import factorial
import json

from .bridges import KB_LO, exp_ceiling
from .geometry import DATA, down, up
from .spectra import _keys, _MISSING, number, require_report, same_json

ZERO=Q(0)
ONE=Q(1)
ORDER=15
JET=6
DEFAULT_Z=Q("1.70")


def _up(x):
    return Q(up(x,16))


def _down(x):
    return Q(down(x,16))


def _mul(a,b):
    prod=[ZERO]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b):
            prod[j+k]+=x*y
    return prod


def _max_range(i):
    """Polynomial for the maximum of two growth lengths on one side."""
    if not i:
        return [ONE]
    d=factorial(i)
    return [ZERO]*i+[Q(2,d*factorial(k)) for k in range(i)]+[Q(1,d*d)]


@lru_cache(maxsize=None)
def _footprint(i):
    """Sum over origins in a fixed interval of i+1 consecutive columns."""
    out=[ZERO]*(2*i+1)
    for j in range(i+1):
        p=_mul(_max_range(j),_max_range(i-j))
        for k,x in enumerate(p):
            out[k]+=x
    return tuple(out)


def _moments(a,order=ORDER):
    """Power integrals of exp(a u)-1 and its odd terms, u in [0,1].

    Coefficient arrays use a fixed positive scale. Product rounding is
    coefficientwise, preserving both inequalities even between grid points.
    """
    d=10**24
    hi=[0]+[(a**i*d/factorial(i)).__ceil__() for i in range(1,JET+1)]
    lo=[0]+[(a**i*d/factorial(i)).__floor__() for i in range(1,JET+1)]
    # Each higher power is bounded by u^JET. Positive coefficient
    # differences in the last entry cover the whole geometric remainder.
    hi[-1]=((exp_ceiling(a)-1-sum(a**i/factorial(i) for i in range(1,JET)))*d).__ceil__()
    def step(c,y,upper):
        v=[0]*(len(c)+JET)
        for i,m in enumerate(c):
            if m:
                for k in range(1,JET+1):
                    v[i+k]+=m*y[k]
        return [(u+d-1)//d for u in v] if upper else [u//d for u in v]
    moments=[(ONE,ZERO)]
    left=right=[d]
    for _ in range(2*order):
        left=step(left,lo,False)
        right=step(right,hi,True)
        a0=sum((v+k)//(k+1) for k,v in enumerate(right))
        b0=sum(left[k]//(k+1) for k in range(1,len(left),2))
        moments.append((Q(a0,d),Q(b0,d)))
    return moments


@lru_cache(maxsize=128)
def _activities(x,t,order=ORDER):
    """A sequence dominating the infinite-line activities, with subtractions."""
    if type(x) is not Q or type(t) is not Q or not 0<=x<=1 or not 0<=t<=1:
        raise ValueError("activity expansion needs dimensionless widths in [0,1]")
    integrals=_moments(x/2,order)
    lam,odd=[],[]
    for i in range(order):
        c=_footprint(i)
        l=_up(t*sum(v*integrals[j][0] for j,v in enumerate(c)))
        a=_down(t*sum(v*integrals[j][1] for j,v in enumerate(c)))
        if not 0<=a<=l:
            raise ArithmeticError("reversed activity limits")
        lam.append(l)
        odd.append(a)
    return tuple(lam),tuple(odd)


def _envelope(x,t,z):
    """Upper generation function W(z) and derivative, before display rounding."""
    if not ONE<z<=4:
        raise ValueError("choose an interval argument above one and at most four")
    if x>1 or t>1:
        return dict(open_reason="outside expansion grid")
    base=2*(exp_ceiling(x)-1)
    if base>=ORDER+1:
        return dict(open_reason="interval tail not bounded")
    single,odd=_activities(x,t)
    tail_scale=t/(1-base/(ORDER+1))
    tail=tail_scale*base**ORDER/factorial(ORDER)
    total=_up(sum(single)+tail)
    if total>4:
        return dict(open_reason="total activity too large")
    q=exp_ceiling(total)
    ratio=base*q*z/(ORDER+1)
    if ratio>=1:
        return dict(open_reason="weighted interval tail too large")
    # A_n = exp(sum_{j<=n} (n+1-j) lambda_j). The positive
    # B_n = q A_{n-1} - A_n is controlled by the remaining activities.
    b=db=ZERO
    product=ONE
    for n in range(1,ORDER):
        product=_up(product*exp_ceiling(sum(single[:n])))
        bn=_up(product*(exp_ceiling(_up(sum(single[n:])+tail))-1))
        b+=bn*z**n
        db+=n*bn*z**(n-1)
    first=tail_scale*(base*q*z)**ORDER/factorial(ORDER)
    rb=_up(first/(1-ratio))
    rdb=_up(first/z*(ORDER/(1-ratio)+ratio/(1-ratio)**2))
    b=_up(b+rb)
    db=_up(db+rdb)
    if b>=1:
        return dict(open_reason="connected expansion not certified")
    # For a lone insertion the odd nested commutators integrate to zero.
    drop=_down(sum(c*z**j for j,c in enumerate(odd,1)))
    ddrop=_down(sum(j*c*z**(j-1) for j,c in enumerate(odd,1)))
    w=_up(1-z+(q*z-1)/(1-b)-drop)
    dw=_up(-1+q/(1-b)+(q*z-1)*db/(1-b)**2-ddrop)
    if min(w,dw)<0:
        raise ArithmeticError("unexpected negative absolute bound")
    return dict(activity_upper=[up(v,16) for v in single],
        isolated_odd_removed=[down(v,16) for v in odd],
        single_tail_upper=up(tail,16),growth_ceiling=up(q,16),
        series_upper=up(b,16),derivative_upper=up(db,16),
        series_tail_upper=up(rb,16),derivative_tail_upper=up(rdb,16),
        interval_sum_upper=up(w,16),marked_sum_upper=up(dw,16),
        path_margin=down(z-1-w,16),cycle_margin=down(1-dw,16))


def check(temperature,leg_width,rung_cost,z=DEFAULT_Z,*,periodic=True):
    """leg_width caps the diameter of the combined operator on each physical
    edge after assigning site terms. rung_cost is the sum
    of product operator norms. All energies in meV. Zero omitted terms."""
    if (not all(type(v) is Q for v in (temperature,leg_width,rung_cost,z)) or
        temperature<=0 or min(leg_width,rung_cost)<0 or type(periodic) is not bool):
        raise ValueError("supply a positive temperature floor, widths and geometry")
    x=_up(leg_width/(KB_LO*temperature))
    t=_up(rung_cost/(KB_LO*temperature))
    terms=_envelope(x,t,z)
    ok="open_reason" not in terms and Q(terms["path_margin"])>=0 and (
        not periodic or Q(terms["cycle_margin"])>=0)
    return dict(status="leg separable" if ok else "open",
        temperature_floor_K=str(temperature),leg_width_upper_meV=str(leg_width),
        rung_product_cost_upper_meV=str(rung_cost),periodic=periodic,
        argument=str(z),dimensionless_leg_width=up(x,16),dimensionless_rung_cost=up(t,16),
        proof=terms,scope="A mixture of products of whole leg states exists for every temperature at or above this input if certified.")


def hot_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","periodic","normalization","temperature_floor_K",
                "leg_width_upper_meV","rung_product_cost_upper_meV","argument"))
    if (data["schema"]!="qr-hot-legs/1" or data["kind"] not in ("model","design","simulation")
        or data["normalization"]!="Gibbs-two-nearest-neighbor-legs"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))):
        raise ValueError("declare a spin model and the local bounds")
    out=check(*(number(data[k]) for k in ("temperature_floor_K","leg_width_upper_meV",
                "rung_product_cost_upper_meV","argument")),periodic=data["periodic"])
    out.update(source=data["source"],kind=data["kind"],assumptions=data["assumptions"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("hot leg certificate mismatch")
    return out


def dimpy(temp,z=DEFAULT_Z):
    box=json.loads((DATA/"inputs.json").read_text())["dimpy"]
    j,r=Q(box["leg_meV"][1]),Q(box["rung_meV"][1])
    return check(temp,j,3*r/4,z)


def study():
    return dict(kind="conditional separable decomposition, spin-only ladder",
                cases=[dimpy(Q(t)) for t in ("1.5","40","46","46.1","46.2","47","50","110")])
