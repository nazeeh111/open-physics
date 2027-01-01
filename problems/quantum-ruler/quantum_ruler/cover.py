"""Two perfect matchings on one alternating cycle.

A rational dual witness lower-bounds the required weight. A second
certificate constructs a mixture attaining an upper bound. Verification
checks both without running the search. See docs/cover.md.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import json

from .geometry import down, up
from .spectra import _MISSING, _keys, number, require_report, same_json

ZERO=Q(0)
ONE=Q(1)
TARGET=Q(1,10**14)


def _root(value,precision=70):
    """Rational enclosure, exact when both parts are perfect squares."""
    if value<0:
        raise ArithmeticError("negative radicand")
    a,b=isqrt(value.numerator),isqrt(value.denominator)
    if a*a==value.numerator and b*b==value.denominator:
        q=Q(a,b)
        return q,q
    scale=10**precision
    r=isqrt(value.numerator*scale*scale//value.denominator)
    return Q(r,scale),Q(r+1,scale)


def _support(c,a,t):
    """Enclose the larger eigenvalue of [[1,c sqrt(t)],[c sqrt(t),ta]]."""
    x=1+t*a
    # The difference of the two caps can shrink as (ct)^2.
    # Preserve absolute accuracy even on long cycles or very small t.
    ct=c*t
    bits=ct.denominator.bit_length()-ct.numerator.bit_length()+1
    places=max(70,28+(604*bits+999)//1000)
    l,h=_root((1-t*a)**2+4*c*c*t,places)
    return (x+l)/2,(x+h)/2


def _rate(c,a,t):
    """Rational approximation on the upper frontier, giving a real state."""
    if a==c*c:
        return ZERO
    return t*c/(_support(c,a,t)[1]-t*(a-c*c))


def _point(c,a,u):
    """Exact scores for the normalized vector X + u (Y' - c X)."""
    if u<0:
        raise ValueError("negative amplitude")
    k=a-c*c
    x=1/(1+k*u*u)
    return x,x*(c+k*u)**2


def _boundary(c,a,x,y):
    """Sign of y - (c sqrt(x)+sqrt((a-c^2)(1-x)))^2."""
    v=y-c*c*x-(a-c*c)*(1-x)
    if v<0:
        return -1
    z=v*v-4*c*c*x*(a-c*c)*(1-x)
    return (z>0)-(z<0)


def _physical(c,x,y):
    return x<=(1+c)/2 or _boundary(c,ONE,x,y)<=0


def _dual(c,a,x,y,t):
    """Safe lower floor at a proposed direction. Zero at a degenerate cap."""
    if not 0<t<=1:
        raise ValueError("the supporting weight must lie in (0,1]")
    b=_support(c,a,t)[1]
    d=_support(c,ONE,t)[1]
    if x+t*y>d:
        raise ArithmeticError("inconsistent dual score")
    return ZERO if x+t*y<=b else (x+t*y-b)/(d-b)


def _mix(w,flip,u,v,t):
    return dict(mode="mixture",weight=str(w),reversed_fraction=str(flip),
                restricted_ratio=str(u),free_ratio=str(v),direction=str(t))


def _read_mix(c,a,x,y,proof):
    _keys(proof,("mode","weight","reversed_fraction","restricted_ratio","free_ratio","direction"))
    w,flip,u,v,t=[number(proof[k]) for k in ("weight","reversed_fraction","restricted_ratio",
                                              "free_ratio","direction")]
    if not 0<=w<=1 or not 0<=flip<=1:
        raise ValueError("mixture weight outside [0,1]")
    h,k=_point(c,a,u)
    r,s=_point(c,ONE,v)
    z=(1-w)*((1-flip)*h+flip*k)+w*r
    z2=(1-w)*((1-flip)*k+flip*h)+w*s
    if z<x or z2<y:
        raise ValueError("mixture misses a required probability")
    lower=_dual(c,a,x,y,t)
    if lower>w or w-lower>TARGET:
        raise ValueError("bracket does not certify the required precision")
    return lower,w


def _special(c,a,x,y):
    if y<=c*c:
        return "single covering"
    if _boundary(c,a,x,y)<=0:
        return "restricted arc"
    if x>=(1+c)/2 and _boundary(c,ONE,x,y)==0:
        return "exposed quantum boundary"
    return None


def _search(c,a,x,y):
    special=_special(c,a,x,y)
    if special:
        return dict(mode=special)
    # First try the common tangent at equal weights. Its face includes
    # the two orientations of the restricted state.
    u,v=_rate(c,a,ONE),_rate(c,ONE,ONE)
    h,k=_point(c,a,u)
    r,s=_point(c,ONE,v)
    if r!=s or h<=k or r+s<=h+k:
        raise ArithmeticError("unexpected central face")
    w=max(ZERO,(x+y-h-k)/(r+s-h-k))
    if w<=1 and x<=(1-w)*h+w*r:
        flip=ZERO if w==1 else min(ONE,((1-w)*h+w*r-x)/((1-w)*(h-k)))
        return _mix(w,flip,u,v,ONE)

    # Away from the corner, moving the support direction slides a chord
    # between two exposed arcs. The verifier relies only on the resulting
    # bracket, never on the floating-point behavior of a root finder.
    lo,hi=ZERO,ONE
    # A near-perfect first test may place the optimum close to t=0.
    # Increase the search budget with the input resolution.
    bits=max(x.denominator.bit_length(),y.denominator.bit_length(),c.denominator.bit_length())
    for _ in range(max(240,2*bits+80)):
        t=(lo+hi)/2
        u,v=_rate(c,a,t),_rate(c,ONE,t)
        h,k=_point(c,a,u)
        r,s=_point(c,ONE,v)
        if r>=x:
            lo=t
        elif h<x or s<=k:
            hi=t
        else:
            w=max(ZERO,(y-k)/(s-k))
            if w<=1 and (1-w)*h+w*r>=x:
                if w-_dual(c,a,x,y,t)<=TARGET:
                    return _mix(w,ZERO,u,v,t)
                lo=t
            else:
                hi=t
    raise ArithmeticError("precision insufficient for a certified mixture")


def _row(c,a,x,y,profile,proof):
    if not isinstance(proof,dict):
        raise ValueError("need a certificate for each profile")
    special=_special(c,a,x,y)
    if special is not None:
        if proof!={"mode":special}:
            raise ValueError("wrong boundary construction")
        l=h=Q(int(special=="exposed quantum boundary"))
    elif proof.get("mode")=="mixture":
        l,h=_read_mix(c,a,x,y,proof)
    else:
        raise ValueError("a primal and dual certificate is required")
    out=dict(profile=profile,restricted_norm_squared=str(a),
        sum_ceiling=up(_support(c,a,ONE)[1],12),excluded=l>0,
        weight_lower=down(l,12),weight_upper=up(h,12),certificate=proof)
    if 0<l<Q(1,10**12):
        out["positive_lower_below_display_resolution"]=str(l)
    return out


def _matchings(matchings,dimension):
    if (type(dimension) is not int or dimension<2 or not isinstance(matchings,list)
        or len(matchings)!=2):
        raise ValueError("need two complete matchings and an integer site dimension of at least two")
    graphs=[]
    for edges in matchings:
        if not isinstance(edges,list) or len(edges)<2:
            raise ValueError("need at least two disjoint pairs in each matching")
        graph={}
        for pair in edges:
            if (not isinstance(pair,list) or len(pair)!=2
                or not all(type(x) is str and x.strip()==x and x for x in pair)
                or pair[0]==pair[1] or any(v in graph for v in pair)):
                raise ValueError("each site must occur once in a matching")
            u,v=pair
            graph[u],graph[v]=v,u
        graphs.append(graph)
    if set(graphs[0])!=set(graphs[1]):
        raise ValueError("matchings have different sites")
    start=next(iter(graphs[0]))
    z=start
    order=[]
    while z not in order:
        order.append(z)
        z=graphs[(len(order)-1)%2][z]
    if z!=start or len(order)!=len(graphs[0]):
        raise ValueError("the union must form one alternating cycle")
    return order


def lower_signal(detected,false_positive,debit):
    """E <= f I + (1-f)P, followed by a loss on the probability scale."""
    if (not all(type(u) is Q and 0<=u<=1 for u in (detected,false_positive,debit))
        or false_positive>=1):
        raise ValueError("probabilities must lie in [0,1], false positive strictly below 1")
    return max(ZERO,(detected-false_positive)/(1-false_positive)-debit)


def compute(dimension,pairs,first,second,proofs=_MISSING):
    if (type(dimension) is not int or dimension<2 or type(pairs) is not int or pairs<2
        or not all(type(x) is Q and 0<=x<=1 for x in (first,second))):
        raise ValueError("invalid dimensions or probability floors")
    c=Q(1,dimension**(pairs-1))
    x,y=max(first,second),min(first,second)
    out=dict(max_overlap=str(c),quantum_sum_ceiling=str(1+c),first_larger=first>=second,
             true_floors=[str(first),str(second)],profiles=[])
    if not _physical(c,x,y):
        return dict(**out,status="inconsistent")
    tests=[(Q(1,dimension**2),"all sites joined")]
    if pairs==dimension==2:
        tests.extend([(Q(1,2),"rank at least three on all pair cuts"),
                      (Q(3,4),"rank four on both matching cuts and at least three on the third")])
    if proofs is not _MISSING and (not isinstance(proofs,list) or len(proofs)!=len(tests)):
        raise ValueError("expected one certificate for each rank test")
    for j,(a,label) in enumerate(tests):
        proof=_search(c,a,x,y) if proofs is _MISSING else proofs[j]
        out["profiles"].append(_row(c,a,x,y,label,proof))
    return dict(**out,status="excluded" if out["profiles"][0]["excluded"] else "unresolved")


def cover_report(data,supplied=_MISSING):
    if supplied is not _MISSING:
        require_report(supplied)
    _keys(data,("schema","kind","source","assumptions","dimension","matchings","normalization","directions"))
    if (data["schema"]!="qr-cover/1" or data["kind"] not in ("measurement","fit","design","simulation","summary")
        or data["normalization"]!="joint-all-pairs-maximally-entangled"
        or not all(type(data[k]) is str and data[k].strip() for k in ("source","assumptions"))
        or not isinstance(data["directions"],list) or len(data["directions"])!=2):
        raise ValueError("specify two all-pair tests with common-state calibration assumptions")
    order=_matchings(data["matchings"],data["dimension"])
    floors=[]
    for d in data["directions"]:
        _keys(d,("reported_lower","false_positive_cap","additional_debit"))
        floors.append(lower_signal(*[number(d[k]) for k in ("reported_lower","false_positive_cap","additional_debit")]))
    proofs=_MISSING
    if supplied is not _MISSING:
        if not isinstance(supplied.get("profiles"),list):
            raise ValueError("missing profiles")
        proofs=[row["certificate"] for row in supplied["profiles"]]
    result=compute(data["dimension"],len(order)//2,*floors,proofs=proofs)
    result.update(kind=data["kind"],cycle=order,source=data["source"],assumptions=data["assumptions"],
                  dimension=data["dimension"],scope="Lower probabilities on one reduced state. Individual profile minima need not share a minimizing state.",
                  input_sha256=sha256(json.dumps(data,sort_keys=True,separators=(',',':')).encode()).hexdigest())
    if supplied is not _MISSING and not same_json(result,supplied):
        raise ValueError("cycle report mismatch")
    return result
