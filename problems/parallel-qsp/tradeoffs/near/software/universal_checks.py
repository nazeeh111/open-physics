"""Independent exact hinge optima and negative tests of universal.py."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
from json import dumps, loads
from random import Random

import universal


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def grid(q):
    return [(d, i) for d in range(q + 1) for i in range(d + 1)]


def hinge_tests(q, width):
    points = grid(q)
    cuts = {Q(i, d) for d, i in points if d}
    plans = {}
    for k in range(1, width + 1):
        for n, m in grid(k * q)[1:]:
            data = universal.solve(n, m, k, q)
            rows = data["rows"]
            check(
                (sum(h * d for h, d, i in rows), sum(h * i for h, d, i in rows)) == (n, m),
                "inventory",
            )
            check(
                all((d, i) in points and h > 0 for h, d, i in rows)
                and sum(h for h, d, i in rows) == k,
                "validity",
            )
            plans[n, m, k] = rows
    for theta in cuts:
        # At this breakpoint the minimum for each target is computed
        # separately by enumerating every legal last slot.
        price = {(d, i): max(0, theta.denominator * i - theta.numerator * d) for d, i in points}
        old = {(0, 0): 0}
        for k in range(1, width + 1):
            cur = {}
            for (d, i), v in price.items():
                for (s, t), u in old.items():
                    pair = s + d, t + i
                    if pair not in cur or cur[pair] > v + u:
                        cur[pair] = v + u
            for (n, m), v in cur.items():
                if n:
                    got = sum(h * price[d, i] for h, d, i in plans[n, m, k])
                    check(got == v, ("hinge optimum", q, k, n, m, theta, v, got))
            old = cur
    return len(plans), len(plans) * len(cuts)


def affine(q):
    """Check accepted triangles independently on every admissible integer row."""
    pts = grid(q)
    cuts = {Q(i, d) for d, i in pts if d}
    prices = [{p: max(0, p[1] * t.denominator - p[0] * t.numerator) for p in pts} for t in cuts]
    cases = 0
    for p, t, r in product(pts, repeat=3):
        n = p[0] + t[0] + r[0]
        m = p[1] + t[1] + r[1]
        rows = [[1, *p], [1, *t], [1, *r]]
        try:
            universal.verify(n, m, 3, q, {"triangle": [p, t, r], "rows": rows})
        except ValueError:
            continue
        u, v = p[0] - r[0], p[1] - r[1]
        w, z = t[0] - r[0], t[1] - r[1]
        check(u * z - w * v == 1, "nonunit area")
        for cost in prices:
            a = (cost[p] - cost[r]) * z - (cost[t] - cost[r]) * v
            b = (cost[t] - cost[r]) * u - (cost[p] - cost[r]) * w
            c = cost[r] - a * r[0] - b * r[1]
            for point in pts:
                cases += 1
                check(
                    cost[point] >= a * point[0] + b * point[1] + c,
                    ("not supporting", p, t, r, point),
                )
    return cases


def failures():
    data = universal.solve(72, 28, 10, 9)
    good = loads(dumps(data))
    check(universal.verify(72, 28, 10, 9, good), "JSON")
    tests = [
        None,
        {},
        data | {"extra": 0},
        data | {"rows": None},
        data | {"triangle": None},
        data | {"rows": []},
    ]
    for field in ("rows", "triangle"):
        for i, row in enumerate(data[field]):
            for j in range(len(row)):
                for value in (-1, 0, False, 1.0, 100, None):
                    bad = deepcopy(data)
                    bad[field][i][j] = value
                    tests.append(bad)
    tests.append(data | {"rows": [[4, 9, 3], [4, 9, 4], [2, 0, 0]]})
    for invalid in tests:
        try:
            universal.verify(72, 28, 10, 9, invalid)
        except ValueError:
            continue
        raise ArithmeticError(invalid)
    inputs = [
        (0, 0, 2, 1),
        (5, -1, 2, 3),
        (8, 9, 4, 2),
        (9, 1, 4, 2),
        (1, 0, 0, 2),
        (3, 1, 3, 0),
        (1, True, 1, 1),
        (2, 1, 2.0, 1),
    ]
    for args in inputs:
        try:
            universal.solve(*args)
        except ValueError:
            continue
        raise ArithmeticError(args)
    try:
        loads(
            '{"triangle":[],"triangle":[],"rows":[]}', object_pairs_hook=universal.checked_pairs
        )
    except ValueError:
        return len(tests) + len(inputs) + 1
    raise ArithmeticError("duplicate JSON key")


def huge():
    rng = Random(128)
    jobs = []
    for e in (8, 30, 72, 180, 400):
        q = 10**e + 7
        for k in (2, 5, 10**e + 3):
            for n in (q * k - 1, q * k // 2, q * k - q // 7):
                for m in (1, n // 3, n // 4 + 1, rng.randrange(n + 1)):
                    jobs.append((n, m, k, q))
    # For the second family an unaccelerated run would take order q steps.
    for q in (10**25 + 3, 10**100 + 3, 10**400 + 3):
        jobs.append((q, 1, 2, q))
        jobs.append((q + 2, 2, 10, q))
    for args in jobs:
        data = universal.solve(*args)
        check(universal.verify(*args, loads(dumps(data))), "large integers")
    return len(jobs)


def main():
    counts = [hinge_tests(q, 6) for q in range(1, 9)]
    total, compared = map(sum, zip(*counts))
    print(total, "targets compared with", compared, "independently optimized hinge costs")
    print(sum(affine(q) for q in range(1, 7)), "direct affine comparisons")
    print(failures(), "invalid inputs and altered certificates rejected")
    print(huge(), "large binary-count cases, up to 401-digit caps")


if __name__ == "__main__":
    main()
