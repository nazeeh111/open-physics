"""Independent checks of universal.py and the integer part of two.tex.
Run with python3 -BSuO counts.py in this directory.
"""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from random import Random

import universal as solver


def need(cond, *context):
    if not cond:
        raise ArithmeticError(*context)


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def cross(a, b, c):
    return (a[0] - c[0]) * (b[1] - c[1]) - (a[1] - c[1]) * (b[0] - c[0])


def hinge(x, a, b):
    d, i = x
    return max(0, b * i - a * d)


def check_anchor(anchors, s):
    # Verify the unique affine interpolant by direct substitution into
    # hinge objectives at every possible change of slope in the parameter.
    p, t, r = anchors
    c = cross(p, t, r)
    need(c == 1, anchors)
    A, B = cross(s, t, r), cross(p, s, r)
    C = 1 - A - B
    for b, a in [s, p, t, r]:
        if b and a not in (0, b):
            need(
                A * hinge(p, a, b) + B * hinge(t, a, b) + C * hinge(r, a, b) <= hinge(s, a, b),
                anchors,
                s,
                a,
                b,
            )
    return int(A < 0) + int(B < 0) + int(C < 0)


def enumerate_proofs(Q):
    # Every valid proof with cap <= Q, including triangles the implementation
    # might never produce for any particular target.
    points = [(d, i) for d in range(Q + 1) for i in range(d + 1)]
    eligible = set()
    tests = count = 0
    distances = Counter()
    for p in points:
        for t in points:
            if det(p, t) <= 0:
                continue
            for r in points:
                if r[0] >= min(p[0], t[0]):
                    break
                if cross(p, t, r) != 1:
                    continue
                if min(det(r, t), det(p, r)) < 0:
                    continue
                q = min(Q, p[0] + t[0] - r[0] - 1)
                anchors = (p, t, r)
                count += 1
                for size in range(max(p[0], t[0]), q + 1):
                    eligible.add((size, *anchors))
                for s in points:
                    if s[0] > q:
                        break
                    distances[check_anchor(anchors, s)] += 1
                    tests += 1
    print(
        "Proof triangles",
        count,
        "cap incidences",
        len(eligible),
        "affine support rows",
        tests,
        "by number of negatives",
        dict(distances),
    )
    return eligible


def audit(n, m, k, q, eligible=None):
    report = solver.solve(n, m, k, q)
    need(solver.verify(n, m, k, q, report))
    anchors = tuple(map(tuple, report["triangle"]))
    if eligible is not None:
        need((q, *anchors) in eligible, n, m, k, q)
    p, t, r = anchors
    need(cross(p, t, r) == 1)
    rows = report["rows"]
    need(1 <= len(rows) <= 3)
    need(
        sum(c for c, d, i in rows) == k
        and sum(c * d for c, d, i in rows) == n
        and sum(c * i for c, d, i in rows) == m,
        n,
        m,
        k,
        q,
        rows,
    )
    for c, d, i in rows:
        need(c > 0 and 0 <= i <= d <= q)
        s = (d, i)
        A, B = cross(s, t, r), cross(p, s, r)
        for b, a in (s, *anchors):
            if b:
                need(
                    A * hinge(p, a, b) + B * hinge(t, a, b) + (1 - A - B) * hinge(r, a, b)
                    == hinge(s, a, b),
                    n,
                    m,
                    k,
                    q,
                    s,
                    b,
                    a,
                )
    return rows


def brute():
    # Direct enumeration of unlabeled tables. Compare the complete vector
    # of positive-part prices, which determines every convex objective.
    states = tables = 0
    for q in range(1, 6):
        Q = [(d, i) for d in range(q + 1) for i in range(d + 1)]
        bends = [(a, b) for b in range(2, q + 1) for a in range(1, b) if gcd(a, b) == 1]
        scores = {x: [hinge(x, a, b) for a, b in bends] for x in Q}
        for k in range(1, 6):
            best = {}
            for T in combinations_with_replacement(Q, k):
                n = sum(x[0] for x in T)
                if n == 0:
                    continue
                m = sum(x[1] for x in T)
                key = n, m
                cost = list(map(sum, zip(*(scores[x] for x in T), strict=True)))
                if key not in best:
                    best[key] = cost
                else:
                    best[key] = list(map(min, best[key], cost))
                tables += 1
            for (n, m), mins in best.items():
                rows = audit(n, m, k, q)
                vals = [sum(c * hinge((d, i), a, b) for c, d, i in rows) for a, b in bends]
                need(vals == mins, n, m, k, q, vals, mins)
                states += 1
    print("Direct enumeration", tables, "tables,", states, "target inventories")


def main():
    allowed = enumerate_proofs(13)
    cases = 0
    for q in range(1, 14):
        for k in range(1, 9):
            for n in range(1, k * q + 1):
                for m in range(n + 1):
                    audit(n, m, k, q, allowed)
                    cases += 1
    print("Solver tables with exhaustively covered proofs", cases)
    brute()
    rng = Random(171537)
    cases = 0
    for b in (5, 20, 70, 192, 256, 512, 1024):
        q = 1 << b
        audit(q + 2, 2, 2, q)
        cases += 1
        for _ in range(20):
            k = rng.getrandbits(2 * b) + 1
            n = rng.randrange(1, k * q + 1)
            m = rng.randrange(n + 1)
            audit(n, m, k, q)
            cases += 1
    print("Long-run and high-bit cases", cases)


if __name__ == "__main__":
    main()
