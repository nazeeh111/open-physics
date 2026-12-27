#!/usr/bin/env python3
"""Independent exact verifier for the transition family. Standard library only.

An integer j represents the entire factor T_d(x)-z_j.  The lower bound
allows partitions of the individual preimages, including unequal loads.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import ceil, isqrt, lcm
from pathlib import Path
import re


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate key")
        return obj
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def rational(x):
    require(type(x) is int or type(x) is str and
            re.fullmatch(r"(0|[1-9][0-9]*)(/[1-9][0-9]*)?", x), "rational")
    return Q(x)


def parse(src):
    require(type(src) is list and len(src) == 6, "expected [d,k,p,m,c,r]")
    d, k, p, m, c, r = src
    require(all(type(t) is int for t in (d, k, p, m)), "non-integer shape")
    require(d in (1, 2) and 1 <= p and 2*p <= k and m >= k and m % k == 0,
            "invalid projection, thread count, exceptional count or order")
    c, r = rational(c), rational(r)
    require(0 < c and 0 <= r and c+r <= Q(1, 8), "outside radial disk")
    return d, k, p, m, c, r


def up(a, b):
    return -(-a // b)


@lru_cache(maxsize=8)
def pi_interval(B):
    """Integer enclosure for B*pi via the alternating arctangent series."""
    def arc(q):
        lo = hi = 0
        denom, j = q, 0
        while True:
            a, b = divmod(B, denom*(2*j+1))
            if a == 0:
                return (lo, hi+1) if j % 2 == 0 else (lo-1, hi)
            if j % 2 == 0:
                lo += a
                hi += a+bool(b)
            else:
                lo -= a+bool(b)
                hi -= a
            j += 1
            denom *= q*q
    a, b = arc(5)
    c, d = arc(239)
    return 16*a-4*d, 16*b-4*c


def cosine(j, m, B):
    """Rigorous B*cos(pi*(4j+1)/(2m)). Use a Taylor series in [0,pi/2]."""
    t = min(4*j+1, 4*m-4*j-1)
    q = min(t, 2*m-t)
    a, b = pi_interval(B)
    x, y = (q*a)//(2*m), up(q*b, 2*m)
    x2, y2 = x*x, y*y
    lo = hi = l = h = B
    i = 0
    while True:
        i += 2
        z = B*B*i*(i-1)
        l, h = l*x2//z, up(h*y2, z)
        if h <= 1:
            # The remaining series starts at this term and decreases.
            lo -= 1
            hi += 1
            break
        if i % 4:
            lo -= h
            hi -= l
        else:
            lo += l
            hi += h
    return (lo, hi) if t <= m else (-hi, -lo)


def ratios(m, c, r, B):
    """Yield dyadic enclosures for |(1+z)/(1-z)|^2, not magnitudes."""
    D = lcm(c.denominator, r.denominator)
    a, b, h = int((1+c)*D), int((1-c)*D), int(r*D)
    x, y = (a*a+h*h)*B, (b*b+h*h)*B
    for j in range(m):
        l, u = cosine(j, m, B) if h else (0, 0)
        require(y-2*b*h*u > 0 and x+2*a*h*l > 0, "imprecise trig bounds")
        yield B*(x+2*a*h*l)//(y-2*b*h*l), up(B*(x+2*a*h*u), y-2*b*h*u)


def perturbation(m, c, r):
    """Floor of -log2(mixture weight) by integer comparisons."""
    if not r:
        return None
    t = (1-c)/r
    a = t.numerator**(2*m)
    b = t.denominator**(2*m)
    return ((a+b)//b).bit_length()-1


def squared_power_up(q, e2, B):
    """Upper bound on q^(e2/2), rounded up at the end."""
    require(0 <= q <= 1 and e2 >= 0, "power domain")
    t = q**e2
    a = up(B*B*t.numerator, t.denominator)
    return Q(isqrt(a-1)+1, B) if a else Q(0)


def errors(d, k, p, m, c, gap, B):
    """Return upper bounds on [0,1] response error and trace bias."""
    extra = Q(1, 1 << min(B.bit_length()-1, gap)) if gap is not None else Q(0)
    # Both compared responses take values in [0,1] on this interval.
    if d == 1:
        high = Q(p, (2*m+2)**2) + c/(1-c)
        low = squared_power_up(c/(1-c), 4*m, B)
        v = min(Q(1), max(high, low)+extra)
        return 2*m+p, v, v
    Z = ((1+c)/(1-c))**(2*m)
    a = (1+c)/2
    high = 2*m*(Q(4, (4*m)**2)+2*c/((1-c)*(4*m-1)))
    low = squared_power_up(a, 2*(4*m+p), B)

    def bound(b2):
        t = Q(b2, 4*m+b2)
        peak = squared_power_up(t, b2, B)*squared_power_up(1-t, 4*m, B)
        # Round up before returning to avoid publishing large denominators.
        return min(Q(1), Q(ceil(B*max(high, low, Z*peak)), B)+extra)
    return 8*m+2*p, bound(2*p), bound(2*p+k-1)


def verify(src, proof, bits=60):
    """Read external input and distinct bin indices. Recompute every bound."""
    d, k, p, m, c, r = parse(src)
    require(type(bits) is int and 8 <= bits <= 512, "precision must be 8 to 512")
    require(type(proof) is dict and set(proof) == {"format", "input", "bins"} and
            proof["format"] == "pqsp-rings-1" and parse(proof["input"]) == parse(src),
            "proof type or input mismatch")
    bins = proof["bins"]
    require(type(bins) is list and len(bins) == k and
            all(type(g) is list and len(g) == m//k for g in bins), "load mismatch")
    indices = [j for g in bins for j in g]
    require(all(type(j) is int for j in indices) and sorted(indices) == list(range(m)),
            "bad root partition")
    require(((1+c)/(1-c))**(m*d) <= (1+Q(d*m, p))**p, "whole norm test")
    # The identity follows from prod_j (u-z_j)=(u-c)^m-i*r^m.
    # r=0 still has m indexed copies. The last p bins take one exception each.
    B = 1 << (bits+2*m.bit_length()+32)
    val = list(ratios(m, c, r, B))
    intervals = []
    paid = B
    price = B
    free_above = True
    for i, group in enumerate(bins):
        low = high = B
        for j in group:
            a, b = val[j]
            low, high = low*a//B, up(high*b, B)
        if i >= k-p:
            require(high**d <= (2*(1+d*m//k))**2 * B**d, "right maximum unproved")
            low = high = B
        else:
            free_above &= low >= B
            low, high = max(low, B), max(high, B)
        intervals.append((Q(low, B), Q(high, B)))
        paid, price = paid*low//B, up(price*high, B)

    if price == B:
        how = "one"
    else:
        require(free_above, "mixed free maxima")
        # The l smallest log ratios correspond to the l odd distances
        # 1,3,...,2l-1 from angle pi. Check the prefix without sorting.
        cut = m*(k-p)//k
        for j in indices[:cut]:
            require(not r or abs(4*j+1-2*m) < 2*cut, "wrong side of cutoff")
        for j in indices[cut:]:
            require(val[j][0] >= B, "additional free objects could lower the price")
        how = "sorted"
    lo, hi = Q(paid, B), Q(price, B)
    require(hi-lo <= hi/Q(1 << bits), "amplitude enclosure too wide")
    gap = perturbation(m, c, r)
    power, response, trace = errors(d, k, p, m, c, gap, B)
    n = d*m+p
    cap = (n+k-1)//k
    runs = ceil(73780*hi*hi)
    multiplier = 1 if d == 2 else 2
    # For the even two-bin case, (12) is an exact-word existence bound.
    # Keep it separate from a fully optimized signed program.
    word = None
    if d == k == 2:
        Z = ((1+c)/(1-c))**(2*m)
        # Round each term upwards to avoid a product of large denominators.
        cap_Z = Q(ceil(Z*B), B)
        tail = Q(up((4**m)*B, 5**m), B)
        word = Q(ceil(B*(3+cap_Z*(3*(Q(1, m)+Q(1, 1 << m))+36*tail))), B)
    return dict(proof=how, degree=2*n, cap=cap,
                squared_factor_norms=tuple(intervals), K_squared=(lo, hi),
                depth=multiplier*cap, total_queries=multiplier*n*runs, trials=runs,
                copies=k*runs, perturbation_bits=gap, target_power=power,
                positive_interval_error=response, trace_power=power+k,
                trace_bias=trace, signed_A_bound=word)


def summary(report):
    def fmt(x):
        if type(x) is Q:
            if max(x.numerator.bit_length(), x.denominator.bit_length()) > 2000:
                return hex(x.numerator)+"/"+hex(x.denominator)
            return str(x)
        if type(x) is tuple:
            return [fmt(t) for t in x]
        if type(x) is int and x.bit_length() > 2000:
            return hex(x)
        return x
    return json.dumps({key: fmt(v) for key, v in report.items()}, sort_keys=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("proof", type=Path)
    ap.add_argument("--bits", type=int, default=60)
    args = ap.parse_args()
    print(summary(verify(read(args.input), read(args.proof), args.bits)))


if __name__ == "__main__":
    main()
