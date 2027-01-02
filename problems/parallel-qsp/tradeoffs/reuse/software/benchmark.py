"""Certify the real-interval norms and compare three packet allocations.

All computations use integers and rational intervals. The finite-state
calculation uses the returned occurrence assignments, without the formula
for the optimum. The comparison with that formula is a separate check.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt
from packets import allocate, example
from threshold import log_interval

UNIT = 10**30


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def ceil(x):
    return -(-x.numerator//x.denominator)


def typ(roots, group):
    return (sum(roots[i] == (1, 0) for i in group),
            sum(roots[i][0] < 0 for i in group))


def states(types):
    """Count selections by their numbers of markers and real backgrounds."""
    d = len(types)
    rows = [Counter() for _ in range(d//2+1)]
    rows[0][0, 0] = 1
    for i, (a, b) in enumerate(types):
        for p in range(min(i+1, d//2), 0, -1):
            for (j, t), mult in rows[p-1].items():
                rows[p][j+a, t+b] += mult
    for p, row in enumerate(rows):
        need(sum(row.values()) == comb(d, p), ("missed subsets", d, p))
    return rows


def all_allocations(d, q):
    """Enumerate every unordered multiset of feasible packet types."""
    pairs = [(j, t) for j in range(3) for t in range(q-j+1)]

    def visit(start, count, markers, real):
        if count == 0:
            if markers == real == 0:
                yield ()
            return
        if markers+real > count*q:
            return
        for index in range(start, len(pairs)):
            j, t = pairs[index]
            if j*count > markers or t > real:
                continue
            for tail in visit(index, count-1, markers-j, real-t):
                yield ((j, t),)+tail

    yield from visit(0, d, 2, (q-2)*d)


def squared_norms(d, q, B, C):
    """Enclose each squared norm on a grid with spacing 1/UNIT."""
    need(C*C > 4*d*q, "These certificates use the strictly concave log case.")

    @cache
    def norm(r, j, t):
        k = q*r-j-t
        need(min(j, t, k) >= 0, ("unavailable type", r, j, t))
        if j == 0:
            return UNIT, UNIT

        def sign(a, den):
            # Sign of the log derivative at x=a/den for x<1.
            return ((t*(den-a)-j*(B*den+a))*(C*C*den*den+a*a)
                    + k*a*(den-a)*(B*den+a))

        lo, hi, den = -1, 1, 1
        if sign(-1, 1) <= 0:
            hi = -1
        else:
            for _ in range(96):
                lo, hi, den = 2*lo, 2*hi, 2*den
                mid = (lo+hi)//2
                v = sign(mid, den)
                if v == 0:
                    lo = hi = mid
                    break
                if v < 0:
                    hi = mid
                else:
                    lo = mid
            need(sign(lo, den) >= 0 >= sign(hi, den), "root bracket")

        def top(left, right):
            return (UNIT*(den-left)**(2*j)*(B*den+right)**(2*t)
                    * (C*C*den*den+max(left*left, right*right))**k)

        bot = den**(2*q*r)*(1+B)**(2*t)*(1+C*C)**k
        low = top(lo, lo)//bot
        high = (top(lo, hi)+bot-1)//bot
        need(0 < low <= high, ("precision", r, j, t))
        return low, high
    return norm


def checks(d, q, B, C):
    norm = squared_norms(d, q, B, C)
    T = d*(q-2)
    low, high = norm(d, 2, T)

    @cache
    def ratio(p, j, t):
        a, b = norm(p, j, t)
        c, e = norm(d-p, 2-j, T-t)
        return Q(a*c, high*UNIT), Q(b*e, low*UNIT)

    def largest(bounds):
        items = list(bounds)
        return max(a for a, b in items), max(b for a, b in items)

    def worst(types):
        table = states(types)
        return {p: largest(ratio(p, j, t) for j, t in table[p])
                for p in range(1, d//2+1)}

    def target(p):
        if p == 1:
            return largest([ratio(1, 1, q-1), ratio(1, 0, q-2)])
        return ratio(p, 2, p*(q-2)+max(0, 4-p))

    return worst, target


def consistent(*intervals):
    lower = max(a for a, b in intervals)
    upper = min(b for a, b in intervals)
    need(lower <= upper, ("disjoint enclosures", intervals))
    a = min(l for l, _ in intervals)
    b = max(r for _, r in intervals)
    need(b-a < Q(1, 10**18), ("coarse agreement", a, b))


def exhaustive(d, q, B, C):
    f = example(d, q, B, C)
    name, groups = allocate(f, d)
    need(name == "sites", "family dispatch")
    worst, target = checks(d, q, B, C)
    answer = worst([typ(f, g) for g in groups])
    values = [worst(x) for x in all_allocations(d, q)]
    need(values, "empty search")
    for p, val in answer.items():
        lo = min(v[p][0] for v in values)
        hi = min(v[p][1] for v in values)
        consistent((lo, hi), val, target(p))
    draws = len(values)*sum(comb(d, p) for p in answer)
    print(f"{d:3d} {q:3d} {B:3d} {C:3d} {len(values):11d} {draws:13d}")
    return len(values), draws


def floor(x):
    return x.numerator//x.denominator


def digits(x, n):
    a, b = divmod(x, 10**n)
    return f"{a}.{b:0{n}d}"


def display(val, n=8, square_root=False):
    """Certify the first n digits after the point by truncation."""
    def approx(a):
        return (isqrt(floor(a*10**(2*n))) if square_root
                else floor(a*10**n))
    left, right = [approx(a) for a in val]
    need(left == right, ("ambiguous digit", left, right))
    return digits(left, n)


def benchmark():
    d, q, B, C = 128, 3, 32, 512
    f = example(d, q, B, C)
    worst, target = checks(d, q, B, C)
    z = Q(1, 2)+Q(d, (1+B)**2)+Q(2*d-2, (1+C)**2)
    need(169*z < d, "insufficient budget")
    print("d=128 q=3 B=32 C=512 n=384")
    print("Z =", z, "< d/169")
    # The qubit observable on the maximally mixed state.
    # R(1/2) = |P(1/2)|^2 / ||P||^2, using the normalized factors.
    lo, hi = squared_norms(d, q, B, C)(d, 2, d*(q-2))
    value = (Q(1, 16)*Q(2*B+1, 2*(B+1))**(2*d)
             * Q(4*C*C+1, 4*(C*C+1))**(2*d-2))
    mixed = [value*UNIT/(2*hi), value*UNIT/(2*lo)]
    print("Maximally mixed qubit trace, truncated:", display(mixed, n=12))
    methods = ("ld", "repair", "sites")
    table = {}
    for rule in methods:
        name, groups = allocate(f, d, rule)
        types = [typ(f, g) for g in groups]
        print(name, "packet types and frequencies", sorted(Counter(types).items()))
        table[name] = worst(types)
    for p in table["sites"]:
        consistent(table["sites"][p], target(p))
        if p >= 2:
            consistent(table["ld"][p], table["repair"][p])
        if p >= 4:
            consistent(table["ld"][p], table["sites"][p])
        else:
            need(table["ld"][p][0] > table["sites"][p][1], "strict gap")
    print("All 64 selection sizes checked.")
    print("K, K^4 and the example trial ceiling. Displayed decimals are truncated.")
    print("Absolute precision 1/100, failure probability 1/20.")
    costs = log_interval(Q(40))
    for p in (1, 2, 3, 4, 32, 64):
        for rule in methods:
            k2 = table[rule][p]
            k4 = [x*x for x in k2]
            trials = [ceil(x*y*20000) for x, y in zip(k4, costs, strict=True)]
            need(trials[0] == trials[1], ("ambiguous trial count", p, rule))
            print(f"{p:3d} {rule:6s} {display(k2,square_root=True):>14}"
                  f" {display(k4,4):>18} {trials[0]:14d}")


if __name__ == "__main__":
    print("Exhaustive checks by packet multisets, all p")
    print("  d   q   B   C multisets     selections")
    totals = [exhaustive(d, q, 2*q-1, 64)
              for d, q in [(5,3), (6,3), (7,4), (8,5), (9,4)]]
    print("Totals:", sum(a for a, b in totals), sum(b for a, b in totals))
    benchmark()
