"""Sharp simultaneous bounds on the two untested pairs of a four-qubit square.

Each test is a coincidence of two maximally entangled pair projections.
The local frames can be different for every edge. There is no twirl.
See docs/order.md for the proof, extremizers and exact decision rules.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json

from .cover import _root, _physical, lower_signal
from .geometry import down, up
from .spectra import _MISSING, _keys, number, require_report, same_json

ZERO=Q(0)
ONE=Q(1)
HALF=Q(1,2)
DIGITS=12


def _check(*values):
    if not all(type(v) is Q and ZERO<=v<=ONE for v in values):
        raise ValueError("give a probability floor in [0,1] for each matching")


def _positive(x):
    return max(ZERO,min(ONE,x))


def _both(p,q):
    # 2 sqrt(q) >= sqrt(p) + sqrt((1-p)/3). Keep the sign before squaring.
    a=4*q-p-(1-p)/3
    return a>=0 and 3*a*a>=4*p*(1-p)


def _cap(p,q):
    """p is largest. Enclose the exact maximum, with feasibility checked first."""
    if p<=Q(1,4):
        return ONE,ONE,"no restriction"
    if not _both(p,q):
        a,b=_root(3*p*(1-p))
        return _positive(HALF-p+a),_positive(HALF-p+b),"one active floor"
    x,y,r=(_root(v) for v in (p,q,p*q))
    def bound(i):
        extra=max(ZERO,6-8*(p+q-r[i]))
        g=(x[i]+y[i]+_root(extra)[i])/3
        return _positive(2*g*g-1)
    return bound(0),bound(1),"two active floors"


def _strict(p,q):
    # Equivalent to both smaller-edge floors beating the opposite-pair cap.
    k=3*p+4*q-2
    return q>HALF and k>0 and k*k>16*p*q


def first(horizontal,vertical):
    _check(horizontal,vertical)
    p,q=max(horizontal,vertical),min(horizontal,vertical)
    result=dict(horizontal_floor=str(horizontal),vertical_floor=str(vertical))
    if not _physical(HALF,p,q):
        return dict(**result,status="inconsistent")
    lo,hi,branch=_cap(p,q)
    if hi<lo or hi-lo>Q(1,10**25):
        raise ArithmeticError("insufficient precision for the diagonal maximum")
    strict=_strict(p,q)
    small=_positive(2*q-1)
    if strict and small<=lo or not strict and small>hi:
        raise ArithmeticError("pair ordering disagrees with the cap")
    return dict(**result,status="sides stronger" if strict else "unresolved",
                horizontal_lower_each=down(_positive(2*horizontal-1),DIGITS),
                vertical_lower_each=down(_positive(2*vertical-1),DIGITS),
                diagonal_upper_each=up(hi,DIGITS),maximum_bracket=[down(lo,DIGITS),up(hi,DIGITS)],
                branch=branch,advantage_lower=down(small-hi,DIGITS),
                advantage_sharp=True)


def last(diagonal):
    _check(diagonal)
    lo,hi,_=_cap(diagonal,ZERO)
    floor=_positive(2*diagonal-1)
    strict=diagonal>Q(3,4)
    if strict and floor<=lo or not strict and floor>hi:
        raise ArithmeticError("pair ordering disagrees with the cap")
    return dict(status="diagonals stronger" if strict else "unresolved",
                diagonal_floor=str(diagonal),diagonal_lower_each=down(floor,DIGITS),
                side_upper_each=up(hi,DIGITS),advantage_lower=down(floor-hi,DIGITS),
                advantage_sharp=True)


def compare(horizontal,vertical,diagonal):
    start=first(horizontal,vertical)
    end=last(diagonal)
    if start["status"]=="inconsistent":
        return dict(status="inconsistent",before=start,after=None)
    reversal=(start["status"]=="sides stronger" and end["status"]=="diagonals stronger")
    return dict(status="strict reversal" if reversal else "unresolved",before=start,after=end,
                diagonal_change_lower_each=down(Q(end["diagonal_lower_each"])-Q(start["diagonal_upper_each"]),DIGITS),
                horizontal_change_upper_each=up(Q(end["side_upper_each"])-Q(start["horizontal_lower_each"]),DIGITS),
                vertical_change_upper_each=up(Q(end["side_upper_each"])-Q(start["vertical_lower_each"]),DIGITS))


def tolerance(horizontal,vertical):
    """Last common debit that can still order the sides strictly, bracketed."""
    b=first(horizontal,vertical)
    if b["status"]!="sides stronger":
        return None
    p,q=max(horizontal,vertical),min(horizontal,vertical)
    l,h=ZERO,q-HALF
    for _ in range(80):
        mid=(l+h)/2
        if _strict(p-mid,q-mid):
            l=mid
        else:
            h=mid
    assert _strict(p-l,q-l) and not _strict(p-h,q-h)
    return dict(sufficient=down(l,DIGITS),insufficient=up(h,DIGITS))


def study():
    from .valence import OBS
    rows={}
    for row in OBS["preparations"][:2]:
        h,v=map(Q,row["values"])
        rows[row["id"]]=dict(debit_boundary=tolerance(h,v),
            grid=[first(h-Q(i,200),v-Q(i,200)) for i in range(31)])
    return dict(kind="sensitivity and proposed third measurement",
                inputs=rows,post_design=[last(Q(i,100)) for i in range(101)])


def order_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","sites","normalization",
                "before_horizontal","before_vertical","after_diagonal"))
    if (data["schema"]!="qr-order/1" or data["kind"] not in ("measurement","design","simulation","fit","summary")
        or data["normalization"]!="joint-two-maximally-entangled-pairs"
        or not isinstance(data["sites"],list) or len(data["sites"])!=4
        or not all(type(s) is str and s and s==s.strip() for s in
                   (data["source"],data["assumptions"],*data["sites"]))
        or len(set(data["sites"]))!=4):
        raise ValueError("specify cyclic site labels, source, and the common-input assumptions")
    vals=[]
    keys=("reported_lower","false_positive_cap","additional_debit")
    for key in ("before_horizontal","before_vertical","after_diagonal"):
        _keys(data[key],keys)
        vals.append(lower_signal(*(number(data[key][k]) for k in keys)))
    out=compare(*vals)
    out.update(kind=data["kind"],source=data["source"],assumptions=data["assumptions"],
               sites=data["sites"],scope="Original two-spin marginal concurrence on each named pair. One common initial state across settings. Separate later preparation.",
               input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(out,supplied):
        raise ValueError("pair-order report mismatch")
    return out
