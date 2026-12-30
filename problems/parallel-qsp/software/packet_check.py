"""Check the half-line inequalities on a box cover, independently of the search."""

import json
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise
from math import isqrt, prod
from pathlib import Path

ONE = 10**24
CASES = ((2, 1), (3, 1), (4, 1), (4, 2), (5, 2))
TESTS = (
    0,
    10,
    25,
    40,
    50,
    75,
    100,
    125,
    150,
    175,
    200,
    230,
    275,
    300,
    330,
    360,
    420,
    475,
    525,
)


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def ceiling(a, b):
    require(a >= 0 and b > 0, "division")
    return (a + b - 1) // b


@lru_cache(None)
def weights(t):
    # 1+x+...+x^80/80!, all arguments in [0,10]. The tail ratio is below 1/8.
    x = Q(t, 100)
    term = Q(1)
    a = term
    for j in range(1, 81):
        term = term * x / j
        a += term
    b = a + term * x / 81 * Q(8, 7)
    return ONE // b, -((-ONE) // a), b


def tables(root):
    obj = json.loads((root / "nodes.json").read_bytes())
    require(type(obj) is list and len(obj) == 6, "degree groups")
    out = []
    points = set(TESTS)
    for d, gr in enumerate(obj):
        require(type(gr) is list and 0 < len(gr) < 100, "table size")
        choices = []
        for row in gr:
            require(type(row) is list and len(row) == d + 1, "monic degree")
            require(
                all(type(t) is int and 0 <= t <= 1000 for t in row)
                and row == sorted(set(row)),
                "nodes",
            )
            points.update(row)
            choices.append(
                tuple(
                    (t, weights(t)[2] / prod(Q(abs(u - t), 100) for u in row if u != t))
                    for t in row
                )
            )
        out.append(choices)
    return out, tuple(sorted(points))


def radius_info(interval, cosines, nodes):
    # Use the exact minimum of a quadratic over the admissible radial segment.
    # Lower distances have units ONE^-1. Upper squared distances have units denominator^-1.
    lo, hi = interval
    c, d = cosines
    x = tuple(Q(i, 100) for i in nodes)
    lower = {}
    for t, i in zip(x, nodes, strict=True):
        r = min(hi, max(lo, t * d))
        q = t * t + r * r - 2 * t * d * r
        lower[i] = isqrt((q * ONE**2) // 1)
    scale = 100 * max(lo.denominator, hi.denominator)
    r, s = int(lo * scale), int(hi * scale)
    h = c.denominator
    a = c.numerator
    denominator = h * scale**2

    def end(t):
        u = t * (scale // 100)
        return u * u * h + max(v * v * h - 2 * u * v * a for v in (r, s))

    envelope = tuple(max(i, j) for i, j in pairwise(map(end, range(801))))
    return lower, envelope, denominator


WEIGHT = tuple(weights(t)[1] for t in range(800))


def norm_bound(info):
    den = ONE * prod(a[2] for a in info)
    return Q(
        max(w * prod(v) for w, *v in zip(WEIGHT, *(x[1] for x in info), strict=True)),
        den,
    )


def dual_lower(ds, formulas):
    best = Q(0)
    for choice in formulas:
        inv = Q(0)
        for t, a in choice:
            if ds[t] == 0:
                break
            inv += a / ds[t]
        else:
            best = max(best, 1 / inv)
    return best


def proof(folder):
    forms, nodes = tables(folder)
    profile = lru_cache(4096)(lambda r, c: radius_info(r, c, nodes))
    base = [dual_lower(dict.fromkeys(nodes, Q(1)), q) for q in forms]

    def leaf(n, box):
        if len(box) == 4:
            l, h = box[0]
            r, s = box[2]
            if s < l:
                return True
            box = [(l, min(h, s)), box[1], (max(l, r), s), box[3]]
        first = box[0][0]
        second = box[2][0] if len(box) == 4 else first
        a = [profile(*box[i : i + 2]) for i in range(0, len(box), 2)]
        value = max(base[n], first * second ** (n - 1))
        for mask in range(1, 2 ** len(a)):
            subset = [u for j, u in enumerate(a) if mask & (1 << j)]
            lower = {
                t: Q(prod(item[0][t] for item in subset), ONE ** len(subset))
                for t in nodes
            }
            value = max(value, dual_lower(lower, forms[n - len(subset)]))
        one = min(norm_bound([d]) for d in a)
        if len(a) == 1:
            cap = one / Q({2: 230, 3: 217, 4: 200}[n], 100)
            if value >= cap:
                return True
            if first == 0:
                return False
            radius = cap / first ** (n - 1)
            return any(
                Q(weights(t)[0] * a[0][0][t], ONE**2)
                * max(0, Q(t, 100) - radius) ** (n - 1)
                >= cap
                for t in TESTS
            )
        value = max(
            value,
            max(
                Q(weights(t)[0] * a[0][0][t], ONE**2)
                * max(0, second - Q(t, 100)) ** (n - 1)
                for t in TESTS
            ),
        )
        pair = norm_bound(a)
        return pair <= 5 * value or (n == 4 and 3 * one * pair <= 50 * value * value)

    return leaf


def verify(folder, emit=True):
    check = proof(folder)
    totals = []
    for n, h in CASES:
        tree = (folder / f"tree-{n}-{h}.txt").read_bytes()
        require(len(tree) < 400000 and tree.endswith(b"\n"), "bad tree")
        stack = [([(Q(0), Q(4)), (Q(-1), Q(1))] * h, 0)]
        count = depth = 0
        for c in tree[:-1]:
            require(stack, "trailing tree data")
            box, level = stack.pop()
            if c == 46:
                require(check(n, box), f"open box {n} {h} {box}")
                depth = max(depth, level)
                count += 1
            else:
                j = c - 48
                require(0 <= j < len(box) and level < 40, "invalid cut")
                l, r = box[j]
                mid = (l + r) / 2
                for interval in ((mid, r), (l, mid)):
                    stack.append(([*box[:j], interval, *box[j + 1 :]], level + 1))
        require(not stack, "incomplete cover")
        totals.append((n, h, count, depth))
        if emit:
            print("degree", n, "radii", h, "boxes", count, "depth", depth, flush=True)
    return totals


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    args = a.parse_args()
    data = verify(args.folder)
    print(sum(row[2] for row in data), "leaves verified on the compact domains")
