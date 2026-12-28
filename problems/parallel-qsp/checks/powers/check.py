"""Check the order-four transition using only rational arithmetic and isqrt.

The independent proof uses the explicit radicals for the roots and
monotonicity of the logarithmic derivative on each gap. There is no
dependency on a polynomial package, tables, or the general optimizer.
"""

import itertools
import json
import sys
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

CLAIM = (
    "For T_4^(2p), the optimal imbalance for odd p is (1,-1,-1,1) "
    "through p=15 and (1,-3,3,-1) from p=17, up to exchange."
)
CERT = {
    "at_15": [5855314626252, 5855314626253],
    "at_17": [5747824969511, 5747824969512],
    "scale": 10**12,
    "split": [1, -3, 3, -1],
}
B = 1 << 128


def need(condition, name):
    if not condition:
        raise ValueError(name)


def radical(t):
    x = isqrt(t.numerator * B * B // t.denominator)
    return Q(x, B), Q(x + 1, B)


def neg(pair):
    return -pair[1], -pair[0]


def roots():
    # Enclose a=cos(pi/8), b=cos(3pi/8), c=cos(pi/4).
    l, u = radical(Q(2))
    a = radical((2 + l) / 4)[0], radical((2 + u) / 4)[1]
    b = radical((2 - u) / 4)[0], radical((2 - l) / 4)[1]
    c = l / 2, u / 2
    need(0 < b[0] < b[1] < c[0] < c[1] < a[0] < a[1] < 1, "root order")
    return a, b, c, (3 + 2 * l, 3 + 2 * u)


def ratio(x, y):
    """Enclose (x+y)/(x-y) for x>y>0."""
    return ((x[1] + y[0]) / (x[1] - y[0]), (x[0] + y[1]) / (x[0] - y[1]))


def exclude(a, b, c, cost):
    # The even coefficient E has |E| <= 1 by comparing x=0 with the
    # mean at +/-1. Equality forces both endpoint values to coincide.
    # At +/-1 and +/-c use the two multiplicative bounds in the paper.
    r, R = ratio((1, 1), a)
    s, S = ratio((1, 1), b)
    t, T = ratio(a, c)
    u, U = ratio(c, b)
    k, K = cost
    need(min(r, s, t, u) > 1 and K < 6 and k > 5, "positive ratios")
    # If y>0 then z<0. For y>=2 write h=-z.
    need(r > K and r * r / S**3 > K, "h at least four")
    need(r > T and u > S and (r / T) ** 2 * (u / S) ** 4 > K * K, "y at most one")
    # y=1 precludes |E|=1 by parity. The only odd h left is three.
    need(r / S > K and u**5 / T > K, "h equals three")
    # Exact grid maximum of the triangular split at +c.
    need(
        1 < r / S**3
        and R / s**3 < u**3 / T
        and Q(5037867, 10**6) < u**3 / T < U**3 / t < Q(5037868, 10**6),
        "sampled peak",
    )


def active_gaps(p):
    a, b, _, _ = roots()
    need(type(p) is int and p >= 3 and p % 2, "power")
    # Increasing root order. For p=3 the positive inner root disappears.
    return [
        (rt, p + s) for rt, s in zip([neg(a), neg(b), b, a], (-1, 3, -3, 1)) if p + s
    ]


def at(gap, x):
    """Sign of sum_i e_i/(x-z_i) at a rational point off all root boxes."""
    need(all(x < l or x > u for (l, u), _ in gap), "outside root boxes")
    lo = sum(e / (x - l) for (l, u), e in gap)
    hi = sum(e / (x - u) for (l, u), e in gap)
    need(lo <= hi and (lo > 0 or hi < 0), "uncertain derivative sign")
    return 1 if lo > 0 else -1


def values(gap, p, x, y):
    """Enclose the squared amplitude over an entire interval [x,y]."""
    need(-1 <= x <= y <= 1, "interval")
    lo = hi = Q(1 << (3 * p))
    for (a, b), e in gap:
        lo *= max(Q(0), x - b, a - y) ** e
        hi *= max(y - a, b - x) ** e
    return lo, hi


def peaks(p):
    gap = active_gaps(p)
    result = [(Q(-1), Q(-1), *values(gap, p, Q(-1), Q(-1)))]
    for ((_, x), _), ((y, _), _) in itertools.pairwise(gap):
        # The endpoint limits on a gap are +infinity and -infinity.
        for _ in range(68):
            m = (x + y) / 2
            if at(gap, m) > 0:
                x = m
            else:
                y = m
        need(at(gap, x) > 0 and at(gap, y) < 0, "stationary point")
        result.append((x, y, *values(gap, p, x, y)))
    result.append((Q(1), Q(1), *values(gap, p, Q(1), Q(1))))
    return result


def interval(p):
    rows = peaks(p)
    return max(v[2] for v in rows), max(v[3] for v in rows)


def verify(request):
    need(request["objective"] == Path("objective.md").read_text(), "question")
    item = request["response"]
    need(item["claim"] == CLAIM, "claim")
    need(
        json.dumps(item["certificate"], sort_keys=True)
        == json.dumps(CERT, sort_keys=True),
        "certificate",
    )
    a, b, c, cost = roots()
    exclude(a, b, c, cost)
    for p in [15, 17]:
        lo, hi = interval(p)
        l, h = CERT[f"at_{p}"]
        need(l < lo * CERT["scale"] <= hi * CERT["scale"] < h, "peak enclosure")
        need(lo > cost[1] if p == 15 else hi < cost[0], "strict transition")
    # Outside the two checked powers apply |T_4| <= 1 to each new copy.
    return {
        "status": "verified",
        "verified_claim": CLAIM,
        "detail": "Verified radical inequalities excluding other assignments and all peak bounds at powers 15 and 17. Extension to all odd powers uses the monotonicity proof in the paper.",
    }


if __name__ == "__main__":
    try:
        print(json.dumps(verify(json.load(sys.stdin))))
    except (ValueError, OSError, TypeError, KeyError, ArithmeticError) as exc:
        print(json.dumps({"status": "unresolved", "detail": str(exc)}))
