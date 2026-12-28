"""Replay a ratio certificate on [0,1]. No optimizer or third-party dependencies."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import prod

from extrema import (
    bound,
    canonical,
    enclosure,
    load,
    natural,
    print_bounds,
    rational,
    require,
)


def instance(raw):
    require(type(raw) is dict and set(raw) == {"sites", "h", "b", "d"}, "input fields")
    require(type(raw["sites"]) is list, "site list")
    z = tuple((rational(a), rational(t)) for a, t in raw["sites"])
    for x, y in z:
        require(y >= 0 and x * x + y * y <= 1, "upper unit disk")
        require(y > 0 or x < 0 or x > 1, "site on [0,1]")
    n = len(z)
    h, b, d = natural(raw["h"], 1), natural(raw["b"], 1), natural(raw["d"])
    require(h <= b <= n and d + h <= n, "invalid budget or degree")
    return z, h, min(b, d + h, n - d), d


def packing(z):
    """Exact square of the smallest packing constant.

    The order of squared distances changes only where two values meet.
    On each resulting interval each distance is minimized at an endpoint
    or at the projection of its own site.
    """
    n = len(z)
    points = {Q(0), Q(1)}
    for i, (a, t) in enumerate(z):
        if 0 < a < 1:
            points.add(a)
        for b, u in z[:i]:
            if a != b:
                x = (a * a + t * t - b * b - u * u) / (2 * (a - b))
                if 0 < x < 1:
                    points.add(x)
    answer = Q(0)
    for x in points:
        dist = sorted((x - a) ** 2 + t * t for a, t in z)
        answer = max(answer, max(Q(j * j, n * n) / v for j, v in enumerate(dist, 1)))
    return answer


def grid(z):
    pts = sorted({Q(j, 8) for j in range(9)} | {a for a, _ in z if 0 < a < 1})
    return [[(x - a) ** 2 + t * t for a, t in z] for x in pts]


def grid_values(data, s):
    return [prod((u**v for u, v in zip(row, s, strict=True)), start=Q(1)) for row in data]


def cost(z, s, depth):
    a, b = bound(z, s, depth, 0, 1)
    c, d = bound(z, tuple(-v for v in s), depth, 0, 1)
    return max(Q(1), a * c), b * d


def enumerate_floor(z, h, b, s, ceiling, depth):
    """All ternary words. A cheap lower test can exclude a word from contention."""
    n = len(z)
    require(n <= 9, "full enumeration supports at most nine sites")
    data = grid(z)
    count = 0
    refined = 0
    runner = None
    for word in product((-1, 0, 1), repeat=n):
        if sum(word) != h or word.count(1) > b:
            continue
        count += 1
        if word == s:
            continue
        values = grid_values(data, word)
        lo = max(values) / min(values)
        if lo < ceiling:
            lo = cost(z, word, depth)[0]
            refined += 1
        runner = lo if runner is None else min(runner, lo)
    return runner, count, refined


def verify(inp, cert, full=False):
    z, h, b, d = instance(inp)
    n = len(z)
    require(
        cert["format"] == "change-1" and canonical(cert["input"]) == canonical(inp),
        "different target",
    )
    require(cert["packing_squared"] == str(packing(z)), "packing bound")
    bits = natural(cert["bits"], 1)
    depth = natural(cert["depth"], 1)
    require(bits <= 256 and depth <= 1024, "precision")
    U, V = cert["upper"], cert["lower"]
    for labels, m in ((U, d + h), (V, d)):
        require(
            type(labels) is list
            and len(set(labels)) == len(labels) == m
            and all(natural(i) < n for i in labels),
            "divisor labels",
        )
    s = tuple(int(i in U) - int(i in V) for i in range(n))
    require(s.count(1) <= b and sum(s) == h, "change budget")
    lo, hi = cost(z, s, depth)
    price = enclosure((lo, hi), bits)
    require(canonical(cert["range_squared"]) == canonical(price), "continuous range")
    result = dict(
        effective_budget=b,
        signs=list(s),
        range_squared=print_bounds(price, bits),
        packing_squared=cert["packing_squared"],
    )
    if full or "global" in cert:
        runner, count, checks = enumerate_floor(z, h, b, s, hi, depth)
        floor = lo if runner is None else min(lo, runner)
        opt = enclosure((floor, hi), bits)
        require(
            (opt[1] - opt[0]) * (1 << bits) <= 8 * opt[0], "insufficient global precision"
        )
        claim = dict(
            optimum=opt,
            words=count,
            refined=checks,
            separated=(runner is None or runner >= hi),
        )
        require(canonical(cert.get("global")) == canonical(claim), "global claim")
        result.update(claim, optimum=print_bounds(opt, bits))
    return result


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("input")
    ap.add_argument("proof")
    ap.add_argument("--require-search", action="store_true")
    opts = ap.parse_args()
    print(
        json.dumps(verify(load(opts.input), load(opts.proof), opts.require_search), indent=2)
    )
