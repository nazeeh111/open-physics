"""Sharp simultaneous robust strip guarantee on [-1,1] for rational roots.

Pass roots (a,b,c) representing (a+i*b)/c. Every occurrence must satisfy
2*a*a <= c*c. Returned packets are lists of zero-based occurrence indices.
All binary scores are exact squared continuous norm ratios. No logarithmic
or transcendental comparisons are used.
"""
from fractions import Fraction as Q
from math import gcd, prod

from pair_partition import check, validate


def ratios_for(roots, d):
    validate(roots, d)
    check(all(2*a*a <= c*c for a,b,c in roots), "outside critical strip")
    return [Q((c-a)**2+b*b,(c+a)**2+b*b) for a,b,c in roots]


def squared_binary(roots, packets):
    d = len(packets)
    ratios = ratios_for(roots,d)
    check(all(len(packet) == len(roots)//d for packet in packets),
          "bad packet sizes")
    all_ids = [i for packet in packets for i in packet]
    check(all(type(i) is int for i in all_ids)
          and sorted(all_ids)==list(range(len(roots))),"bad root allocation")
    values = sorted(prod(ratios[i] for i in packet) for packet in packets)
    total = prod(values)
    base = max(total, Q(1))
    lo = hi = Q(1)
    scores = []
    for p in range(1,d//2+1):
        lo *= values[p-1]
        hi *= values[-p]
        scores.append(max(base,hi,total/lo)/base)
    return scores


def exponent(d,q,p):
    if p > d//2:
        p = d-p
    check(0 <= p <= d//2,"bad selection size")
    return Q(2*q*p*(d-p),d*q + (d-2*p if q%2 else 2*p))


def _bound_power(x, k, bits):
    """Outward dyadic interval for x**k as lo * 2^e through hi * 2^e."""
    a, b = x.numerator, x.denominator
    e = a.bit_length()-b.bit_length()-bits
    lo, rem = divmod(a << max(-e,0), b << max(e,0))
    base = lo,lo+int(rem!=0),e
    product = 1,1,0

    def multiply(f,g):
        u,v,h = f
        w,y,i = g
        left,right = u*w,v*y
        drop = max(0,right.bit_length()-bits)
        return left >> drop, -(-right >> drop), h+i+drop

    while k:
        if k%2:
            product = multiply(product,base)
        k >>= 1
        if k:
            base = multiply(base,base)
    return product


def _compare(a,e,b,f):
    # Compare a*2**e and b*2**f without enormous shifts.
    if not a or not b:
        return (a>b)-(a<b)
    h = a.bit_length()+e-b.bit_length()-f
    if h:
        return 1 if h>0 else -1
    a <<= max(e-f,0)
    b <<= max(f-e,0)
    return (a>b)-(a<b)


def powers_leq(pair1,pair2):
    """Exact order on positive rational powers of costs at least one."""
    x,u = pair1
    y,v = pair2
    if x==y:
        return x==1 or u<=v
    if x==1 or y==1 or u==v:
        return x<=y
    a,b = u.numerator*v.denominator,u.denominator*v.numerator
    common = gcd(a,b)
    a,b = a//common,b//common
    for bits in (64,128):
        l,h,e = _bound_power(x,a,bits)
        r,t,f = _bound_power(y,b,bits)
        if _compare(h,e,r,f) <= 0:
            return True
        if _compare(l,e,t,f) > 0:
            return False
    return x**a <= y**b


def peak(roots,packets):
    d = len(packets)
    q = len(roots)//d
    best = Q(1),Q(1)
    for p, score in enumerate(squared_binary(roots,packets),1):
        candidate = score, 1/exponent(d,q,p)
        if powers_leq(best,candidate):
            best = candidate
    return best


def trial_packets(roots,d):
    ratios = ratios_for(roots,d)
    q = len(roots)//d
    order = sorted(range(d*q), key=ratios.__getitem__,reverse=True)
    rows = [order[j:j+d] for j in range(0,d*q,d)]
    primary = [[] for _ in range(d)]
    for j, row in enumerate(rows):
        forward = (j==q//2) if q%2 else (j<q//2)
        for i,t in enumerate(row if forward else reversed(row)):
            primary[i].append(t)
    yield primary
    if q%2 == 0 or q==1:
        return
    greedy = [[] for _ in range(d)]
    loads = [Q(1)]*d
    for row in rows:
        for i,t in zip(sorted(range(d), key=loads.__getitem__), row):
            loads[i] *= ratios[t]
            greedy[i].append(t)
    yield greedy


def assign_strip(roots,d):
    choices = list(trial_packets(roots,d))
    if len(choices) == 1:
        return choices[0]
    u,v = choices
    return u if powers_leq(peak(roots,u),peak(roots,v)) else v


def regroup_worst(roots,packets,allowed):
    """Return exact worst squared ratio for arbitrary allowed size lists."""
    d = len(packets)
    scores = [Q(1)]+squared_binary(roots,packets)
    sizes = set()
    for group in allowed:
        check(all(type(p) is int and p > 0 for p in group)
              and sum(group)==d,"invalid grouping")
        reachable = {0}
        for p in group:
            reachable |= {j+p for j in reachable}
        sizes |= reachable
    check(sizes,"empty grouping family")
    return max(scores[min(p,d-p)] for p in sizes)
