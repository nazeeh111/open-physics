#!/usr/bin/env python3
"""Exact companion to the Clifford response proof. Run without -O."""

from fractions import Fraction as Q
from itertools import chain, combinations, permutations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Run without -O")

# Characteristic polynomials in ascending degree.
QUARTIC = (72, -156, 88, -17, 1)
LOW = Q(1831, 200)
S = LOW - 4


def value(t):
    return sum(x * t**j for j, x in enumerate(QUARTIC))


def det(rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        z = (-1) ** sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        for j in range(n):
            z *= rows[j][p[j]]
        total += z
    return total


def polynomial(matrix, coeff):
    # Compare at n+1 points. Both polynomials have degree at most n.
    n = len(matrix)
    assert len(coeff) == n + 1
    for t in range(n + 1):
        rows = [
            [t * int(i == j) - x for j, x in enumerate(r)] for i, r in enumerate(matrix)
        ]
        assert det(rows) == sum(x * t**j for j, x in enumerate(coeff))


def quotient(matrix, groups, wanted):
    assert len(groups) == len(wanted)
    assert all(len(h) > 0 for h in groups)
    assert len(set(chain.from_iterable(groups))) == sum(map(len, groups))
    for row, g in zip(wanted, groups, strict=True):
        for i in g:
            assert row == [sum(matrix[i][j] for j in f) for f in groups]


def lower():
    assert value(LOW) < 0 < value(Q(2289, 250))
    for j in range(5):
        assert value(9 + j) == j**4 + 19 * j**3 + 115 * j**2 + 213 * j - 36
    rows = []
    for x, h, k, e, f in product(range(4), *([range(2)] * 4)):
        support = set()
        for i, j in product(range(2), repeat=2):
            a = (i if x < 2 else h, j if not x & 1 else k, e)
            b = (i if x >= 2 else h, j if x & 1 else k, f)
            if x == 2:
                a = (j ^ h, j ^ e, j ^ h ^ e)
                b = (i ^ k, i ^ f, i ^ k ^ f)
            support.add((i, j, *a, *b))
        rows.append(support)
    g = [[len(a & b) for a in rows] for b in rows]
    groups = [
        [0, 5, 10, 15, 48, 53, 58, 63],
        [16, 21, 26, 31],
        [32, 41],
        [33, 40],
        [38, 47],
    ]
    q = [
        [5, 2, 1, 1, 0],
        [4, 4, 1, 0, 1],
        [4, 2, 4, 0, 0],
        [4, 0, 0, 4, 0],
        [0, 2, 0, 0, 4],
    ]
    quotient(g, groups, q)
    poly = [a - 4 * b for a, b in zip((0, *QUARTIC), (*QUARTIC, 0), strict=True)]
    polynomial(q, poly)
    assert all(
        g[i][j] == 0
        for i in chain.from_iterable(groups)
        for j in set(range(64)).difference(chain.from_iterable(groups))
    )
    x, y = Q(919704, 100000), Q(915561, 100000)
    assert x**3 - 14 * x**2 + 47 * x - 26 < 0 < value(y)
    assert Q(3241, 1000) ** 2 > Q(21, 2) and Q(2237, 1000) ** 2 > 5
    assert (x - y) / 16 > Q(2739, 1000) * Q(94, 100000)
    print("Quartic bracket and physical 64-row parity strategy verified.")


def comparisons():
    # Four endpoint-to-mixed entries, in order (0,p), (0,q), (3,p), (3,q).
    def test(u, v, w, z, r):
        a = [[S, -1, -u, -v], [-1, S, -w, -z], [-u, -w, S, -r], [-v, -z, -r, S]]
        assert all(det([row[:n] for row in a[:n]]) > 0 for n in range(1, 5))

    h = Q(71, 50)
    assert h * h > 2
    test(2, 2, 2, 2, 1)
    for i in range(4):
        test(*[h if j == i else 2 for j in range(4)], h)
        test(*[1 if j == i else 2 for j in range(4)], 2)
    for pair in combinations(range(4), 2):
        test(*[h if j in pair else 2 for j in range(4)], 2)
    print("All 15 scalar comparison matrices passed.")


def compressions():
    for r, d, t, u, k in [(3, 0, Q(1), Q(1), 1), (2, 1, Q(3, 2), Q(9, 8), 3)]:
        h = 4 / (S - 1)
        a, b = h * (1 + t) / 2**d, h * (1 + u)
        c, e = h * (1 + 1 / u), h * (1 + 1 / t)
        assert a + b < S and c + e < S
        p, q = 1 / (S - a - b), 1 / (S - c - e)
        f, g = 1 / (S - max(a, b)), 1 / (S - max(c, e))
        L = Q(1, 2 ** (4 - r))
        assert (p + f) * q / 2 < L and p * (q + g) / 2 < L and f * q < L
        A, B = g / (L - f * g), q / (L - f * q)
        assert (p - f) * (A + (B - A) / 2**k) < Q(843 if r == 3 else 575, 1000)
    print("Both compression cases passed using exact fractions.")


def exceptional_component():
    # Coordinates are the four-bit r with z=r. Divide the table by four.
    grid = list(product(range(4), repeat=2))
    matrix = []
    for u, v in grid:
        row = []
        for i, j in grid:
            val = 4 * int(u == v == i == j == 0)
            val += int(u == i == 0) + int(v == j == 0)
            val += int((u ^ i) == (v ^ j))
            row.append(val)
        matrix.append(row)
    groups = [[], [], [], []]
    for i, (u, v) in enumerate(grid):
        t = 0 if u == v == 0 else 1 if not u * v else 2 if u == v else 3
        groups[t].append(i)
    q = [[7, 6, 3, 0], [1, 5, 0, 2], [1, 0, 3, 0], [0, 2, 0, 2]]
    quotient(matrix, groups, q)
    polynomial(q, QUARTIC)
    assert all(
        sum(q[i][k] * q[k][l] * q[l][j] for k, l in product(range(4), repeat=2)) > 0
        for i, j in product(range(4), repeat=2)
    )
    print("Exceptional 16-entry component and quartic polynomial verified.")


def main():
    lower()
    comparisons()
    compressions()
    exceptional_component()
    folder = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=folder, ignore_cleanup_errors=True) as temp:
        executable = Path(temp) / "tables"
        run(
            [
                "clang++",
                "-std=c++17",
                "-O3",
                "-ftrapv",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(folder / "translations.cpp"),
                "-o",
                str(executable),
            ],
            check=True,
        )
        run([str(executable)], check=True)


if __name__ == "__main__":
    main()
