"""Exact all-shape regrouping for one or two real rational sites.

The input format is shared with solve.py. The arrangement of the input
packets is discarded. Outputs use zero-based packet indices. A missing
family denotes all binary cuts. The envelope applies also to complex sites.
"""
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter

from packet_io import problem, require


def shapes(d, family):
    if family is None:
        family = ((p, d - p) for p in range(1, d // 2 + 1))
    result = tuple(tuple(g) for g in family)
    require(result and all(len(g) > 1 and
                           all(type(m) is int and m > 0 for m in g) and
                           sum(g) == d for g in result), "invalid group sizes")
    return result


def sums(g, skip=None):
    """One construction per attainable sum, omitting a designated group."""
    paths = {0: None}
    for i, r in enumerate(g):
        if i != skip:
            for total in tuple(paths):
                paths.setdefault(total + r, (i, total))
    return paths


def vertices(g, j):
    # j packets B, the others A. A completely pure grouping attains
    # the upper bound given by the product of all individual norms.
    if j in sums(g):
        indices = [None]
    else:
        # Equal-size groups are interchangeable.
        indices = [g.index(r) for r in dict.fromkeys(g)]
    for i in indices:
        paths = sums(g, i)
        for total in paths:
            if not (total == j if i is None else total < j < total + g[i]):
                continue
            row = [0] * len(g)
            if i is not None:
                row[i] = j - total
            while total:
                h, total = paths[total]
                row[h] = g[h]
            yield tuple(row)


def optimum(data, family=None):
    """Return (optimal squared ratio, balanced input, worst grouping)."""
    left, right, packets = problem(data)
    d, q = len(packets), len(packets[0])
    counts = Counter(root for packet in packets for root in packet)
    require(len(counts) <= 2 and all(h == 0 for x, h in counts),
            "expect one or two real sites")
    z, w = min(counts)[0], max(counts)[0]
    m = counts[z, 0]
    a, j = divmod(m, d)
    rows = []
    for i in range(d):
        r = a + int(i < j)
        rows.append([[str(root), "0"] for root in [z] * r + [w] * (q - r)])
    balanced = {"interval": [str(left), str(right)], "packets": rows}

    @lru_cache(maxsize=None)
    def peak(k, h):
        r = a * k + h
        s = q * k - r
        tests = [left, right]
        if r and s:
            t = (r * w + s * z) / (r + s)
            if left < t < right:
                tests.append(t)
        return max((x - z)**(2*r) * (x - w)**(2*s) for x in tests)

    best, plan = Q(-1), None
    for g in shapes(d, family):
        for extras in vertices(g, j):
            score = Q(1)
            for k, h in zip(g, extras):
                score *= peak(k, h)
            if score > best:
                best, plan = score, (g, extras)
    g, extras = plan
    ordinary, extra = iter(range(j, d)), iter(range(j))
    groups = tuple(tuple(next(extra) for _ in range(h)) +
                   tuple(next(ordinary) for _ in range(k-h))
                   for k, h in zip(g, extras))
    return best / peak(d, j), balanced, groups


def crossing(n, m, u, v):
    """Sign is that of z - z_star at the nonnegative fraction u/v <= 1."""
    s = n - m
    a = n**n * (u*v)**(m*s) * (v**m + u**m)**m * (v**s + u**s)**s
    b = m**m * s**s * (v**n - u**n)**n
    return a - b


def _parameters(d, q, tolerance):
    require(type(d) is int and d >= 2 and type(q) is int and q >= 1,
            "invalid degree or packet count")
    require(type(tolerance) in (int, Q) and 0 < tolerance <= 1, "bad accuracy")


def bracket(d, q, p, tolerance):
    """Directed enclosure of the squared two-site envelope for the sum p."""
    _parameters(d, q, tolerance)
    require(type(p) is int and 1 <= p <= d//2, "invalid selection size")
    n = d * q
    power = 2 * q * p * (d - p)
    lo, hi = Q(0), Q(1)
    while not lo or (hi / lo)**power > 1 + tolerance:
        mid = (lo + hi) / 2
        if crossing(n, p, mid.numerator, mid.denominator) <= 0:
            lo = mid
        else:
            hi = mid
    return hi**(-power), lo**(-power)


def envelope(d, q, family=None, tolerance=Q(1, 10**6)):
    """Return lower, upper squared price and the still-possible worst counts."""
    _parameters(d, q, tolerance)
    if family is None:
        sizes = range(1, d // 2 + 1)
    else:
        sizes = sorted({p for g in shapes(d, family) for p in sums(g)
                        if 0 < 2*p <= d})
    intervals = {p: bracket(d, q, p, tolerance) for p in sizes}
    low = max(a for a, _ in intervals.values())
    high = max(b for _, b in intervals.values())
    possible = tuple(p for p, (_, b) in intervals.items() if b >= low)
    return low, high, possible
