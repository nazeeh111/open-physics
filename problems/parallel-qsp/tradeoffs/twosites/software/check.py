"""Independent small integer checks and replay of stored two-site certificates."""
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json

from envelope import bracket, generate
from envelope_read import (cost_interval, directed_sign, need,
                           problem, read, verify)


def exact_sign(n, m, a, d):
    r, s = m, n-m
    lhs = n**n * (a*d)**(r*s) * (d**r+a**r)**r * (d**s+a**s)**s
    rhs = r**r * s**s * (d**n-a**n)**n
    return (lhs > rhs) - (lhs < rhs)


def value(v):
    m, e = v
    return m * Fraction(2)**e


def small():
    @lru_cache(None)
    def pair(n, m):
        _, p, w = problem(n, n, 1, 24)
        lo, hi = bracket(n, m, p, w, False)
        d = 1 << p
        need(exact_sign(n, m, lo, d) < 0 < exact_sign(n, m, hi, d), "direct signs")
        for a in [1, lo, lo+1, hi, d-1]:
            actual = exact_sign(n, m, a, d)
            need(directed_sign(m, n-m, a, p, w, False) <= actual <=
                 directed_sign(m, n-m, a, p, w, True), "directed comparison")
        return lo, hi

    cases = checked = steps = 0
    for n in range(2, 31):
        for q in range(1, n):
            k = (n+q-1)//q
            b, p, w = problem(n, k, q, 24)
            verdict = verify(n, k, q, 24, generate(n, k, q, 24))
            d = 1 << p
            lower, upper = [], []
            for m in range(1, b+1):
                lo, hi = pair(n, m)
                loss = m * (n-m*q)
                left, right = cost_interval(n, q, m, [lo, hi], p, w)
                a, c = Fraction(d, hi)**loss, Fraction(d, lo)**loss
                need(value(left) <= a <= c <= value(right), "direct cost enclosure")
                lower.append(a)
                upper.append(c)
                checked += 1
            # This comparison is independent of the search and directed arithmetic.
            best = max(range(b), key=lower.__getitem__)
            need(all(j == best or upper[j] < lower[best] for j in range(b)), "winner")
            need(verdict["minority_candidates"] == [best+1], "claimed count")
            need(value(verdict["amplitude_cost_lower"]) <= lower[best]
                 and value(verdict["amplitude_cost_upper"]) >= upper[best], "maximum")
            for i in range(1, b-1):
                # exp(a) <= 1/(1-a) for a=q/(9n).
                need((1-Fraction(q, 9*n))*lower[i]**2 > upper[i-1]*upper[i+1],
                     "second difference")
                steps += 1
            cases += 1
    print("Exact small test", cases, "caps,", checked, "counts,",
          steps, "curvature comparisons,", pair.cache_info().misses, "roots")


def invalid():
    args = (40, 10, 4, 48)
    d = generate(*args)
    bad = [dict(d, first=True), dict(d, first=2), dict(d, first=5),
           dict(d, last=6), dict(d, arbitrary=1), dict(d, request=[40, 10, 5, 48]),
           dict(d, brackets=d["brackets"][1:]), dict(d, brackets=d["brackets"][::-1])]
    for row in ([1, 2], [True, 2], [1, 9], [2.0, 3], [7], [1, 0], [10**100, 10**100+1]):
        x = deepcopy(d)
        x["brackets"][0] = row
        bad.append(x)
    # A plausible local candidate with its own true brackets, but too far left.
    _, p, w = problem(*args)
    outside = [bracket(40, i, p, w, False) for i in (1, 2, 3)]
    bad.append(dict(d, first=2, last=2, brackets=outside))
    for x in bad:
        try:
            verify(*args, x)
        except ValueError:
            continue
        raise ValueError("invalid proof accepted")
    adjacent = dict(d, first=3, last=4,
                    brackets=[bracket(40, i, p, w, False) for i in (2, 3, 4, 5)])
    need(verify(*args, adjacent)["minority_candidates"] == [4], "two-candidate proof")
    integer = generate(*args, bisection=True)
    need(verify(*args, integer) == verify(*args, d), "integer replay")
    print("Rejected", len(bad), "altered certificates, checked adjacent and bisection paths")


def instances():
    base = Path(__file__).resolve().parent.parent / "cases"
    expected = [
        ("ten", (40, 10, 4, 48), 4),
        ("spare", (72, 10, 9, 48), 4),
        ("binary", (4398046511104, 1099511627776, 4, 48), 492840480126),
        ("large", (10**24, 10**18, 10**6, 48), 484386764246457792),
    ]
    for name, args, optimum in expected:
        d = read(base/(name+".json"))
        result = verify(*args, d)
        need(result["minority_candidates"] == [optimum], "expected count")
        print(name, json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    instances()
    invalid()
    small()
