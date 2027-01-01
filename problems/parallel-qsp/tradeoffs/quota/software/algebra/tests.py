"""Adversarial checks independent of the fast rectangle program.

Use python3 -BSO tests.py.  These regressions check the exact arithmetic
and selected instances. The maxima over a finite grid are lower bounds.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from exact import (
    canonical,
    cuts,
    divide,
    isolate,
    mul,
    quadratic_roots,
    remainder,
    sign,
    squarefree,
)
from geometry import Graph, along, graphs, price
from quota_exact import parse, read, solve
from study import audit_witness

HERE = Path(__file__).resolve().parent
T = Counter()


def need(b, *message):
    if not b:
        raise ArithmeticError(message)


def algebra():
    rng = Random(816291)
    for i in range(300):
        a, b = sorted([rng.randrange(1, 13), rng.randrange(1, 13)])
        p = tuple(rng.randrange(-(10**7), 10**7) for j in range(b))
        q = tuple(rng.randrange(-(10**7), 10**7) for j in range(a))
        need(remainder(p, q) == divide(p, q)[1], p, q)
        T["pseudo-divisions"] += 1
    # Rational roots, repeated factors, roots outside the interval,
    # coincident endpoint roots, and tight dyadic bisection boundaries.
    for p in [25, 87, 156]:
        a = F(1, 1 << p)
        targets = [-1 + a, -F(1, 3), -a, 0, a, F(1, 3), 1 - a]
        poly = (1, 0, 1)
        for j, x in enumerate([-2, -1, *targets, 1, 2]):
            for _ in range(1 + j % 2):
                poly = mul(poly, canonical((-x, 1)))
        bands = isolate(squarefree(poly), 20)
        need(len(bands) == len(targets))
        for v, (l, h) in zip(targets, bands, strict=True):
            need(l <= v <= h and h - l <= F(1, 1 << 20), v, l, h)
            T["clustered roots"] += 1
    # Nonsquare radicals whose first 157 binary digits need not separate.
    rootsets = [
        quadratic_roots((-1, 0, 2)),
        quadratic_roots((-15, 0, 30)),
        quadratic_roots((-(2**160) - 1, 0, 2**161)),
    ]
    need(rootsets[0] == rootsets[1])
    samples = list(cuts(set.union(*rootsets)))
    need(len(samples) == 5)
    need([sign((-1, 0, 2), x) for _, x, _ in samples] == [1, 1, -1, 1, 1])
    T["radical intervals"] = len(samples)


def envelope():
    """Price all canonical groups directly, without sorting quotas."""
    gen = Random(67290)
    for n in range(2, 9):
        m = n // 2
        masks = [sum(1 << i for i in r) for r in combinations(range(n), m)]
        families = []
        for group in range(1, 1 << n):
            size = group.bit_count()
            if size % 2 and size < 2 * m:
                families.append(
                    [
                        i
                        for i, t in enumerate(masks)
                        if (t & group).bit_count() <= size // 2
                    ]
                )
        for _ in range(34):
            s = gen.randint(1, n)
            labels = list(range(s)) + [gen.randrange(s) for _ in range(n - s)]
            a, b = ([gen.randrange(6) for _ in range(s)] for _ in range(2))
            counts = tuple(labels.count(i) for i in range(s))
            v = [
                prod((a if mask >> j & 1 else b)[i] for j, i in enumerate(labels))
                for mask in masks
            ]
            truth = max(min(v[i] for i in members) for members in families)
            need(price(a, b, counts)[0] == truth, n, counts, a, b, truth)
            T["nonnegative envelopes"] += 1
    # Long multiplicity runs, where scanning every j is affordable here.
    for _ in range(80):
        s = gen.randint(2, 8)
        counts = tuple(gen.randint(1, 60) for _ in range(s))
        pairs = [(gen.randrange(1, 20), gen.randrange(1, 20)) for _ in counts]
        pairs[0] = (gen.randrange(0, 2), pairs[0][1])
        pairs[-1] = (pairs[-1][0], gen.randrange(0, 2))
        seq = sorted(
            [p for p, n in zip(pairs, counts, strict=True) for i in range(n)],
            key=lambda p: F(p[0], sum(p)),
        )
        m = len(seq) // 2
        best = max(
            prod(
                pair[0 if (i < j or 2 * j <= i <= m + j) else 1]
                for i, pair in enumerate(seq, 1)
            )
            for j in range(1, m + 1)
        )
        a, b = zip(*pairs, strict=True)
        need(price(a, b, counts)[0] == best, counts, pairs)
        T["long envelopes"] += 1


def grid(doc):
    """Independent four-probe max-min over every labelled group and cut."""
    z = [(F(a), F(h)) for a, h, n in doc["types"] for _ in range(n)]
    n = len(z)
    m = n // 2
    xs = [F(i, 4) for i in range(-4, 5)]
    # Add actual real zeros as possible probes, including the diagonal.
    xs = sorted(set(xs) | {a for a, h in z if not h and -1 <= a <= 1})
    values = []
    for x in xs:
        v = [F(1)]
        for a, h in z:
            v += [y * ((x - a) ** 2 + h) for y in v]
        values.append(v)
    full = (1 << n) - 1
    rows = [i for i in range(1, full) if i.bit_count() == m]
    products = [
        [v[i] * w[full ^ i] for i in rows] for v, w in product(values, repeat=2)
    ]
    baseline = max(v[full] for v in values)
    answer = baseline
    for g in range(1 << n):
        split = [(g & i).bit_count() for i in rows]
        for d in range(m):
            a = [j for j, i in enumerate(split) if i <= d]
            b = [j for j, i in enumerate(split) if i > d]
            if not a or not b:
                continue
            floors = [
                max(min(v[j] for j in group) for v in products) for group in (a, b)
            ]
            answer = max(answer, min(floors))
            T["four-probe quota cuts"] += 1
    return answer


def study_small():
    docs = [
        [[-1, 0, 1], [1, 0, 1]],
        [[0, 0, 5]],
        [[0, 0, 1], [0, "1/3", 2], [0, "2/3", 1], [0, 1, 1]],
        [[1, 0, 2], [-1, 0, 1], [0, "1/100", 2]],
        [["1/3", "1/7", 2], ["-1/3", "1/7", 2], [0, 0, 1]],
        [[-2, 0, 1], [2, 1, 1], [0, 0, 2], [-1, 0, 2]],
        [
            [-1, 0, 1],
            [1, 0, 1],
            ["1/4", "1/8", 1],
            ["1/2", "1/16", 1],
            ["1/2", "3/5", 1],
        ],
        read(HERE / "switch-case.json")["types"],
    ]
    for i, z in enumerate(docs):
        doc = {"k": 2, "types": z}
        r = solve(doc, 24)
        other = solve(doc, 31, all_arcs=True)
        a, b = map(F, r["lambda_squared"])
        c, d = map(F, other["lambda_squared"])
        need(a <= d and c <= b, "all arcs", i, r, other)
        if not i:
            need(a <= 16 <= b, "endpoint example")
        if i == 2:
            need(len(graphs(parse(doc))) == 1, "coincident graphs")
        need(
            grid(doc) <= b * F(r["full_squared_norm"][1]),
            "grid exceeds continuous upper",
            i,
        )
        T["count witness rows"] += audit_witness(doc, r)
        T["continuous probes"] += 1


def switch():
    """Expand the active product independently and bound its derivative near the root."""
    doc = read(HERE / "switch-case.json")
    answer = solve(doc, 52)
    need(answer["status"] == "strict" and len(answer["contenders"]) == 1)
    item = answer["contenders"][0]
    need(item["kind"] == "switch" and item["graph"] == [[-13, -120], [120, 256]])
    g = Graph(*[tuple(q) for q in item["graph"]])
    z = parse(doc)
    a, b = map(F, item["x"])
    c, d = map(F, item["y"])
    need(-1 < a < b < 0 < c < d < 1)

    # Direct expansion over the known integer switch parametrization.
    def coeffs(v):
        out = [F(0)] * (len(v) - 1)
        for i, t in enumerate(v[1:]):
            out[i] = (i + 1) * t
        return out

    def convolve(p, q):
        result = [F(0)] * (len(p) + len(q) - 1)
        for i, u in enumerate(p):
            for j, v in enumerate(q):
                result[i + j] += u * v
        return result

    def numerator(row):
        f = [F(1)]
        for s, k in zip(z, row, strict=True):
            if k:
                factors = (s.a**2 + s.h, -2 * s.a, 1)
            else:
                t, u = -13 - 120 * s.a, -120 - 256 * s.a
                factors = (
                    t * t + s.h * 120**2,
                    2 * t * u + 2 * 120 * 256 * s.h,
                    u * u + s.h * 256**2,
                )
            f = convolve(f, factors)
        return f

    f = numerator(item["row"])
    need(
        f == numerator([0, 1, 1, 0, 0]) == numerator([0, 1, 0, 1, 0]),
        "two competing prices",
    )
    # Denominator (120+256x)^6. Sign flip and a first derivative
    # of constant sign across the tiny interval imply one interior critical point.
    v = [
        x - 6 * 256 * y for x, y in zip(convolve(coeffs(f), [120, 256]), f, strict=True)
    ]

    def at(poly, x):
        return sum(t * x**k for k, t in enumerate(poly))

    need(at(v, a) > 0 > at(v, b))
    need(at(coeffs(v), a) + (b - a) * sum(map(abs, coeffs(coeffs(v)))) < 0)
    need(g.at(a) == d and g.at(b) == c)
    # At the exact optimum the first two ratios tie and the following
    # three are strictly ordered. No other switching arc crosses this box.
    bounds = []
    for site in z:
        low, high = sorted((s - site.a) ** 2 + site.h for s in (a, b))
        if a <= site.a <= b:
            low = site.h
        l, h = sorted((s - site.a) ** 2 + site.h for s in (c, d))
        if c <= site.a <= d:
            l = site.h
        bounds.append((low / h, high / l))
    need(max(bounds[i][1] for i in (2, 3)) < bounds[0][0])
    need(bounds[0][1] < bounds[1][0] and bounds[1][1] < bounds[4][0])
    need(answer["witness"]["group"] == [0, 2, 3] and answer["witness"]["quota"] == 1)
    p = along(z, item["row"], g)
    need(len(p) == 9 and sign(p, a) * sign(p, b) < 0)
    for h in graphs(z):
        if h == g:
            continue
        # No other graph can meet this arc on the bracket.
        w = h.equality(g)
        need(abs(at(w, a)) > (b - a) * sum(map(abs, coeffs(w))))
    print("Switch numerator of the reduced derivative, constant coefficient first")
    print(*p)


def bad_inputs():
    for x in [
        [],
        [[1, -1, 1]],
        [[0, 0, True]],
        [[0, 0, 1], [0, 0, 1]],
        [[1, 0, 1]],
        [[1.0, 0, 2]],
        [[0, "0", 2, 1]],
        [[0, 0, 0]],
        [[True, 1, 2]],
    ]:
        try:
            parse({"k": 2, "types": x})
        except ValueError:
            T["bad inputs"] += 1
        else:
            raise ArithmeticError(x)


if __name__ == "__main__":
    algebra()
    envelope()
    bad_inputs()
    study_small()
    switch()
    print(dict(T))
