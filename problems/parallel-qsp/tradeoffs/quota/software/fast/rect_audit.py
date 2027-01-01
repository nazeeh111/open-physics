"""Independent two-dimensional audit of the smaller saved comparisons.

No sorted orders, interval maxima from the main solver, or saved subdivision
trees are used. All labeled subsets, group masks and valid quotas are tried.
A fresh cover uses integer Bernstein controls and polynomial derivatives.
"""

import csv
import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path

from rect_reference import parse

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i + j] += v * w
    return tuple(out)


def derivative(a):
    return tuple(i * v for i, v in enumerate(a) if i)


def bern(a):
    """Integer Bernstein coefficients multiplied by d!."""
    d = len(a) - 1
    raw = [a[i] * factorial(i) * factorial(d - i) for i in range(d + 1)]
    return tuple(sum(comb(k, i) * raw[i] for i in range(k + 1)) for k in range(d + 1))


def child(a, right):
    """One child, adding 2^d to the common multiplicative scale."""
    values = []
    while a:
        values.append(a[-1 if right else 0] << (len(a) - 1))
        a = tuple(a[i] + a[i + 1] for i in range(len(a) - 1))
    return tuple(reversed(values)) if right else tuple(values)


def masks(n, k):
    return [sum(1 << i for i in s) for s in combinations(range(n), k)]


def evaluate(coeff, x):
    t = (x + 1) / 2
    a = 0
    for v in reversed(coeff):
        a = a * t + v
    return a


def independent(doc, record, lower, upper):
    q = [coeff for coeff, k in parse(doc) for _ in range(k)]
    n = len(q)
    require(2 <= n <= 8, "small-instance audit")
    m = n // 2
    rows = masks(n, m)
    groups = [g for g in range(1, 1 << n) if g.bit_count() % 2 and g.bit_count() < 2 * m]
    # Each target cut contains at least one of these oriented classes on
    # one of its two sides. Check the containment directly, even for ties.
    families = [
        sum(1 << j for j, r in enumerate(rows) if (r & g).bit_count() <= g.bit_count() // 2)
        for g in groups
    ]
    for group in range(1 << n):
        counts = [(r & group).bit_count() for r in rows]
        for limit in range(m + 1):
            selected = sum(1 << j for j, count in enumerate(counts) if count <= limit)
            require(any((f & selected) in (0, f) for f in families), "uncovered quota")
    coverage = [
        sum(1 << i for i, f in enumerate(families) if (f >> j) & 1) for j in range(len(rows))
    ]
    allgroups = (1 << len(groups)) - 1

    def poly(row):
        p = (1,)
        for i, v in enumerate(q):
            if (row >> i) & 1:
                p = mul(p, v)
        return p

    whole = poly((1 << n) - 1)
    first = [poly(r) for r in rows]
    second = [poly((1 << n) - 1 - r) for r in rows]
    price = evaluate(whole, F(record["peak"]))
    require(price > 0, "full witness vanished")
    target = price * upper**2
    if lower > 1:
        x, y, G = record["probe"]
        x, y = F(x), F(y)
        mask = offset = 0
        for i, (_, _, count) in enumerate(doc["types"]):
            if i in G:
                mask |= ((1 << count) - 1) << offset
            offset += count
        prices = []
        for i, r in enumerate(rows):
            a, b = (x, y) if (r & mask).bit_count() <= mask.bit_count() // 2 else (y, x)
            prices.append(evaluate(first[i], a) * evaluate(second[i], b))
        # Independently bound H by subdividing the full polynomial.
        cap = min(prices) / (lower**2)
        stack = [(bern(whole), factorial(2 * n), 0)]
        while stack:
            v, scale, depth = stack.pop()
            if max(v) * cap.denominator <= cap.numerator * scale:
                continue
            require(depth < 80, "independent lower check did not close")
            for right in (0, 1):
                stack.append((child(v, right), scale << (2 * n), depth + 1))

    def controls(first):
        @lru_cache(maxsize=1024)
        def get(cell):
            if cell == 1:
                return first
            return tuple(child(v, cell % 2) for v in get(cell // 2))

        return get

    f = controls(tuple(map(bern, first)))
    g = controls(tuple(map(bern, second)))
    # This polynomial has the sign of the centered sum of derivatives.
    signs = controls(
        tuple(
            bern(
                tuple(
                    (n - m) * l - m * r
                    for l, r in zip(mul(derivative(a), b), mul(a, derivative(b)), strict=True)
                )
            )
            for a, b in zip(first, second, strict=True)
        )
    )
    p = controls((bern(whole),))
    scale = factorial(2 * m) * factorial(2 * (n - m))
    agenda = [(1, 1, 0)]
    accepted = slopes = depth = 0
    while agenda:
        x, y, k = agenda.pop()
        depth = max(depth, k)
        require(k < 76 and accepted < 20000, "independent cover budget")
        bound = (target.numerator * scale << (2 * n * k)) // target.denominator
        covered = 0
        for a, b, c in zip(f(x), g(y), coverage, strict=True):
            if max(a) * max(b) <= bound:
                covered |= c
        if covered == allgroups:
            accepted += 1
            continue
        parent = x
        other = y
        while parent != other:
            parent //= 2
            other //= 2
        if min(p(parent)[0]) > 0:
            pos = neg = covered
            for a, c in zip(signs(parent), coverage, strict=True):
                if max(a) <= 0:
                    pos |= c
                if min(a) >= 0:
                    neg |= c
            if (x < y or pos == allgroups) and (x > y or neg == allgroups):
                accepted += 1
                slopes += 1
                continue
        for i in (0, 1):
            for j in (0, 1):
                agenda.append((2 * x + i, 2 * y + j, k + 1))
    return len(rows), len(groups), accepted, slopes, depth


def audit(base):
    with (base / "results.csv").open(encoding="utf8") as stream:
        for row in csv.DictReader(stream):
            if int(row["n"]) > 8:
                continue
            name = row["case"]
            doc = json.loads((base / (name + ".json")).read_bytes())
            rec = json.loads((base / (name + ".proof.json")).read_bytes())
            result = independent(doc, rec, F(row["Lambda_lo"]), F(row["Lambda_hi"]))
            print(name, *result, flush=True)


if __name__ == "__main__":
    audit(HERE / "cases")
