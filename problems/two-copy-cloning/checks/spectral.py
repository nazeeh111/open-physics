#!/usr/bin/env python3
"""Rational checks for the three-flag construction and the cosine quadrature.

This program checks algebra in the proof, independently of any eigensolver.
The argument for all degrees and the perturbation argument are in the paper.
"""

from fractions import Fraction as F
from itertools import product


def check(value, message):
    if not value:
        raise AssertionError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def transpose(a):
    return list(zip(*a, strict=True))


def matvec(a, b):
    return [dot(row, b) for row in a]


def product_matrix(a, b):
    return [matvec(transpose(b), row) for row in a]


def combine(a, x, b, y):
    return [a * i + b * j for i, j in zip(x, y, strict=True)]


def address():
    # Unnormalized vectors in the a,b,c,h basis.
    e = [(1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 0)]
    f = [(1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 0)]
    return e, f


def frame(rows):
    return [
        tuple(a * (g == i) for i in range(3) for a in v) for g in range(3) for v in rows
    ]


def overlap(a, b):
    return F(dot(a, b) ** 2, dot(a, a) * dot(b, b))


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def mixer(v, pairs):
    a = identity(9)
    for i, j in pairs:
        a[i][i] = a[j][j] = (1 + v) / 2
        a[i][j] = a[j][i] = (1 - v) / 2
    return a


def support(e, f, pairs):
    groups = list(pairs)
    groups += [(i,) for i in range(9) if not any(i in h for h in pairs)]
    # At most one old overlap contributes to each new overlap.
    return all(
        sum(dot(e[i], f[j]) != 0 for i, j in product(a, b)) <= 1
        for a, b in product(groups, repeat=2)
    )


def flags():
    e, f = address()
    a, b = frame(e), frame(f)
    t0 = [[overlap(x, y) for y in b] for x in a]
    check(t0 == [list(row) for row in transpose(t0)], "symmetry")
    check(all(sum(row) == 1 for row in t0), "row normalization")
    for u in a, b:
        check(
            all(dot(u[i], u[j]) == 0 for i in range(9) for j in range(i)),
            "spectral columns",
        )
    pairs = [(2, 6), (5, 7)]
    labels = [0, 1, 0, 0, 1, 1, 0, 1, 0]
    powers = [0, 0, 1, 0, 0, 1, 1, 1, 2]
    check(
        all(
            labels[i] == labels[j] and powers[i] == powers[j] and i // 3 != j // 3
            for i, j in pairs
        ),
        "preserved records and orthogonal flags",
    )
    check(support(a, b, pairs), "squaring before or after rotation")
    check(not support(a, b, [(0, 6), (5, 7)]), "interference control")
    for v in e, f:
        check(all(dot(v[2], v[j]) == 0 for j in (0, 1)), "third component")
        check(combine(1, v[0], 1, v[1]) == [2, 0, 0, 0], "common endpoint")

    g = [F(x, 2) for x in (0, 0, 1, 0, 0, 1, -1, -1, 0)]
    u = [x / 3 for x in combine(4, matvec(t0, g), -1, g)]
    a0 = [u, g]
    check(product_matrix(a0, transpose(a0)) == identity(2), "two-plane")
    for v in (F(0), F(1, 3), F(4, 5), F(1)):
        x, y = mixer(v, pairs), mixer(v * v, pairs)
        t = product_matrix(product_matrix(x, t0), y)
        small = [[F(1, 4), 3 * v * v / 4], [3 * v / 4, v**3 / 4]]
        # Compare as vectors in the full nine-dimensional space in both orders.
        for j, r in enumerate(a0):
            check(
                matvec(t, r) == matvec(transpose(a0), transpose(small)[j]),
                "right invariant plane",
            )
            check(
                matvec(transpose(t), r) == matvec(transpose(a0), small[j]),
                "left invariant plane",
            )
        for k in (F(-1), F(0), F(5, 13), F(1), F(2)):
            z = [k**a for a in powers]
            w = [0 if i % 3 == 2 else z[i] for i in range(9)]
            check(
                dot(g, z) == 0 and dot(u, z) == 2 * (1 - k) * (2 + k) / 3, "amplitude"
            )
            for t1, m in ((t, x), (transpose(t), y)):
                check(
                    combine(1, z, -k, matvec(t1, z))
                    == [(1 - k / 2 - k * k / 2) * a for a in matvec(m, w)],
                    "contact",
                )
    print("Three flags, two rotations, both invariant planes and contact verified")


def cosine_terms(n):
    # The mean of T_k over roots of T_n is zero for 0<k<2n.
    # Verify the discrete inner products independently by Newton sums.
    f, g = [1], [0, 1]
    for _ in range(n - 1):
        f, g = g, combine(2, [0] + g, -1, f + [0, 0])
    c = [F(a, g[-1]) for a in g[::-1]]
    sums = [F(n)]
    for k in range(1, 2 * n):
        s = sum(c[j] * sums[k - j] for j in range(1, min(n, k - 1) + 1))
        sums.append(-s - (k * c[k] if k <= n else 0))
    a, b = [1], [0, 1]
    mu = [sums[0] / n]
    for k in range(1, 2 * n):
        mu.append(dot(b, sums[: k + 1]) / n)
        a, b = b, combine(2, [0] + b, -1, a + [0, 0])
    check(mu == [1] + [0] * (2 * n - 1), "Chebyshev means")
    for i, j in product(range(n), repeat=2):
        check(
            (mu[i + j] + mu[abs(i - j)]) / 2
            == (F(1, 2) if i == j > 0 else int(i == j)),
            "cosine interpolation",
        )
    return n * n


if __name__ == "__main__":
    flags()
    count = sum(cosine_terms(n) for n in range(10, 42, 2))
    print("Discrete inner products checked", count)
