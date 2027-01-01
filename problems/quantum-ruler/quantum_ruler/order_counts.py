"""A fixed-sample test of a reversal of the ordering on six pairs.

The five inequalities form one intersection-union test. No individual
confidence limits are reported from its component tests. See docs/shots.md.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt,lcm
import json

from .cover import _physical
from .order import tolerance
from .extent import sqrt_ceiling
from .geometry import down,up
from .matching import _ln_interval
from .spectra import _keys,number,_MISSING,require_report,same_json

ZERO=Q(0)
ONE=Q(1)
HALF=Q(1,2)
LABELS=("horizontal","vertical","diagonal")
DEFAULT=(Q(".915"),Q(".01"),Q(".05"),Q(".01"),Q(".003"),Q(".005"))
MEANS=(Q(".78"),Q(".66"),Q(".80"))


def _scale(risk):
    """Round sqrt(log(1/risk)/2) upward before defining a decision."""
    k=(risk.denominator//risk.numerator).bit_length()-1
    log_hi=k*_ln_interval(Q(2))[1]+_ln_interval(Q(1,2**k)/risk)[1]
    return sqrt_ceiling(log_hi/2,20)


def _design(tangent,risk,miss,false_positive,operator_error,drift):
    r=tangent
    if (any(type(a) is not Q for a in (tangent,risk,miss,false_positive,operator_error,drift))
        or not Q(2,3)<r<Q(3,2) or not 0<risk<1 or not 0<miss<1
        or not 0<=false_positive<1 or not 0<=operator_error<=1 or not 0<=drift<=1):
        raise ValueError("invalid predeclared slope, risks or effect limits")
    unit=1-false_positive
    cost=false_positive+operator_error+unit*drift
    tests=[
        ("horizontal majority",(ONE,ZERO,ZERO),HALF),
        ("vertical majority",(ZERO,ONE,ZERO),HALF),
        ("first tangent",(3-2*r,4-2/r,ZERO),Q(2)),
        ("second tangent",(4-2*r,3-2/r,ZERO),Q(2)),
        ("diagonal dominance",(ZERO,ZERO,ONE),Q(3,4)),
    ]
    scores=[(name,w,target*unit+sum(w)*cost) for name,w,target in tests]
    return dict(tangent=str(r),decision_risk=str(risk),miss_risk=str(miss),
                false_positive=str(false_positive),operator_error=str(operator_error),
                drift=str(drift),guard_tail=str(miss/10),miss_per_score=str(4*miss/25)),scores,unit,cost


def _dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def _split(total,requirements):
    """Intersect exact integer intervals in the size of the first batch."""
    lo,hi=1,total-1
    if lo>hi:
        return None
    for a,b in requirements:
        d=lcm(a.denominator,b.denominator)
        s=int((total+a-b)*d)
        disc=s*s-4*d*int(a*d)*total
        if disc<0:
            return None
        t=isqrt(disc)
        lo=max(lo,-((t-s)//(2*d)))
        hi=min(hi,(s+t)//(2*d))
        if lo>hi:
            return None
    return lo,hi


def _allocation(requirements):
    equal=max((a+b).__ceil__() for a,b in requirements)
    l,h=1,2*equal
    while h-l>1:
        m=(l+h)//2
        if _split(m,requirements):
            h=m
        else:
            l=m
    x,y=_split(h,requirements)
    if _split(h-1,requirements):
        raise ArithmeticError("a smaller total would meet the inequalities")
    first=(x+y)//2
    if any(a/first+b/(h-first)>1 for a,b in requirements):
        raise ArithmeticError("wrong allocation")
    return first,h-first,[x,y],equal


def plan(means=MEANS,config=DEFAULT):
    """Exact minimum for this five-score sufficient power prescription."""
    if (len(means)!=3 or any(type(x) is not Q or not 0<=x<=1 for x in means)):
        raise ValueError("supply three target detected probabilities")
    meta,scores,unit,cost=_design(*config)
    a=_scale(Q(meta["decision_risk"]))
    b=_scale(Q(meta["miss_per_score"]))
    info=dict(**meta,target_detected=list(map(str,means)),decision_scale=str(a),miss_scale=str(b))
    p,q=[max(ZERO,(w-cost)/unit) for w in means[:2]]
    if not _physical(HALF,max(p,q),min(p,q)):
        return dict(**info,status="incompatible targets",trials=None)
    before=[]
    last=None
    for name,w,u in scores:
        gap=_dot(w,means)-u
        if gap<=0:
            return dict(**info,status="target misses a score",score=name,trials=None)
        amounts=[(v*(a+b)/gap)**2 for v in w]
        if amounts[2]:
            last=amounts[2].__ceil__()
        else:
            before.append(amounts[:2])
    h,v,interval,equal=_allocation(before)
    # Cauchy-Schwarz at a feasible point without strict ordering gives
    # a necessary number of initial trials for *every* positive slope.
    lim=tolerance(p,q)
    if lim is None:
        raise ArithmeticError("positive scores should force strict order")
    total_floor=((a+b)/(unit*Q(lim["insufficient"])))**2
    if means[0]==means[1]:
        # At identical targets, the two tangents have the same gap.
        # Their weight vectors differ by (1,-1). The variance costs
        # cannot both attain the simpler Cauchy-Schwarz lower limit.
        symmetric=10*((a+b)/(3*(means[0]-cost)-2*unit))**2
        total_floor=max(total_floor,symmetric)
    if total_floor>h+v:
        raise ArithmeticError("violated the slope-independent bound")
    return dict(**info,status="design",trials=[h,v,last],total=h+v+last,
        initial_necessary_all_slopes=total_floor.__ceil__(),
        optimality_proven_across_slopes=total_floor.__ceil__()==h+v,
        horizontal_range_at_minimum=interval,equal_initial_trials_each=equal,
        total_if_all_equal=3*max(equal,last),
        scope="Minimum for the stated sufficient inequalities at this fixed slope and risk split.")


def readout(joint,trials,config=DEFAULT):
    if len(joint)!=3 or len(trials)!=3 or any(type(k) is not int or type(n) is not int
            or not 0<=k<=n or n<=0 for k,n in zip(joint,trials,strict=True)):
        raise ValueError("use three integer counts and corresponding fixed positive trial totals")
    meta,scores,unit,cost=_design(*config)
    a=_scale(Q(meta["decision_risk"]))
    guard=_scale(Q(meta["guard_tail"]))
    means=[Q(k,n) for k,n in zip(joint,trials,strict=True)]
    tests=[]
    for name,w,u in scores:
        excess=_dot(w,means)-u
        radius2=a*a*sum(v*v/n for v,n in zip(w,trials,strict=True))
        passed=excess>0 and excess**2>radius2
        tests.append(dict(name=name,coefficients=list(map(str,w)),threshold=str(u),
            empirical_excess=down(excess,12),radius=up(sqrt_ceiling(radius2,20),12),
            passed=passed))
    # A separate diagnostic can withhold a decision but never create one.
    limits=[max(ZERO,(v-cost-sqrt_ceiling(guard**2/n,20))/unit)
            for v,n in zip(means[:2],trials[:2],strict=True)]
    ok=_physical(HALF,max(limits),min(limits))
    status="check calibration" if not ok else "strict reversal" if all(t["passed"] for t in tests) else "unresolved"
    return dict(**meta,status=status,joint=list(joint),trials=list(trials),checks=tests,
                compatible_guard=ok,guard_floors=[down(x,12) for x in limits],
                scope="One joint decision on three independent fixed batches under calibrated effect limits. Risk applies to the reversal only.")


def count_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    params=("tangent","decision_risk","miss_risk","false_positive","operator_error","drift")
    _keys(data,("schema","kind","source","assumptions","sites","normalization",*params,*LABELS))
    if (data["schema"]!="qr-order-counts/1" or data["kind"] not in ("measurement","design","simulation")
        or data["normalization"]!="fixed-independent-joint-pair-counts"
        or not isinstance(data["sites"],list) or len(data["sites"])!=4
        or not all(type(s) is str and s==s.strip() and s for s in
                (data["source"],data["assumptions"],*data["sites"])) or len(set(data["sites"]))!=4):
        raise ValueError("state the fixed count design and its calibration model")
    config=tuple(number(data[k]) for k in params)
    for k in LABELS:
        _keys(data[k],("trials","joint"))
    out=readout([data[k]["joint"] for k in LABELS],[data[k]["trials"] for k in LABELS],config)
    out.update(kind=data["kind"],sites=data["sites"],source=data["source"],assumptions=data["assumptions"],
        input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("count decision mismatch")
    return out
