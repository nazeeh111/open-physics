#!/usr/bin/env python3
"""Integer checks of the original bounds and the two permutation quotients.

The full referee state is optimized by taking the top eigenvalue of N* N / 16,
where N consists of the four Bell contractions with the 1/2 omitted.  Python
3.10+ suffices.  Decimal expansions at the end are for display only.
"""

from fractions import Fraction
from itertools import product
from math import sqrt

if not __debug__:
    raise SystemExit("Do not use -O. This program uses assertions.")


def charpoly(matrix):
    """Faddeev--LeVerrier, leading coefficient first."""
    d = len(matrix)
    f = [[int(i == j) for j in range(d)] for i in range(d)]
    coeff = [1]
    for k in range(1, d + 1):
        f = [
            [sum(a * b for a, b in zip(row, col, strict=True)) for col in zip(*f)]
            for row in matrix
        ]
        tr = sum(f[i][i] for i in range(d))
        assert tr % k == 0
        coeff.append(-tr // k)
        for i in range(d):
            f[i][i] += coeff[-1]
    assert not any(map(any, f))
    return coeff


def multiply(*polynomials):
    a = [1]
    for b in polynomials:
        c = [0] * (len(a) + len(b) - 1)
        for i, v in enumerate(a):
            for j, z in enumerate(b):
                c[i + j] += v * z
        a = c
    return a


def gram(rows):
    assert all(len(row) == 4 for row in rows)
    return [[sum(m[i] * n.get(i, 0) for i in m) for n in rows] for m in rows]


def controlled(y, bits):
    """Naig and Fenner's controlled -iY in the forward response."""
    t, u = divmod(bits, 2)
    if y == 1 and u == 0:
        return 2 * (1 - t) + u, 1 - 2 * t
    if y == 2 and t == 0:
        return 2 * t + 1 - u, 1 - 2 * u
    return bits, 1


def original_bounds():
    rows = [{} for _ in range(16)]
    for r, a, b, x in product(range(4), repeat=4):
        alice, s = controlled(x, a)
        bob, t = controlled(3 - x, b)
        if r == ((alice & (3 - x)) | (bob & x)):
            unused = (alice & x) | (bob & (3 - x))
            rows[4 * x + unused][16 * r + 4 * a + b] = s * t
    polynomial = charpoly(gram(rows))
    # N* N has the same 16 nonzero eigenvalues and 48 additional zeros.
    assert polynomial == multiply(
        *([[1, -2]] * 2 + [[1, -3]] * 3 + [[1, -4]] * 2 + [[1, -5]] * 3),
        [1, -7, 4],
        [1, -10, 8],
        [1, -11, 22],
    )
    cap = [
        [4 if x == y else 1 if {x, y} == {0, 3} else 2 for x in range(4)]
        for y in range(4)
    ]
    assert charpoly(cap) == multiply([1, -3], [1, -2], [1, -11, 14])
    print("Naig--Fenner lower factors and comparison polynomial verified")
    print("Original interval", (5 + sqrt(17)) / 16, (11 + sqrt(65)) / 32)


def pulled_rows(g):
    """Row support from independent Bell labels. g acts on pulled-back kets."""
    d = len(g) // 4
    assert len(g) == 4 * d and sorted(g) == list(range(4 * d))

    def swap(t):
        return d * (2 * (t // d % 2) + t // (2 * d)) + t % d

    identity = list(range(4 * d))
    h = [swap(g[swap(i)]) for i in identity]
    gates = [(identity, identity), (g, h), (h, g), (identity, identity)]
    rows = []
    for x, (alice, bob) in enumerate(gates):
        for u, ea, eb in product(range(4), range(d), range(d)):
            row = {}
            for r in range(4):
                a = d * ((r & (3 - x)) | (u & x)) + ea
                b = d * ((u & (3 - x)) | (r & x)) + eb
                row[(r * 4 * d + alice[a]) * 4 * d + bob[b]] = 1
            rows.append(row)
    return rows


def overlap(g):
    # Twice the normalized partial trace on the first wire.
    m = len(g) // 2
    return [
        [sum(g[j + k] == i + k for k in (0, m)) for j in range(m)] for i in range(m)
    ]


def compatible(g):
    # For an overlap C, the projections commute iff C*C is a projection.
    c = overlap(g)
    b = [[sum(u * v for u, v in zip(a, d, strict=True)) for d in c] for a in c]
    return all(
        sum(b[i][k] * b[k][j] for k in range(len(b))) == 4 * b[i][j]
        for i in range(len(b))
        for j in range(len(b))
    )


def quotient(rows, classes, expected):
    g = gram(rows)
    assert len({i for c in classes for i in c}) == sum(map(len, classes))
    for i, row in enumerate(g):
        want = next(
            (q for c, q in zip(classes, expected, strict=True) if i in c),
            [0] * len(classes),
        )
        if [sum(row[j] for j in c) for c in classes] != want:
            return False
    return True


def permutation_checks():
    patel = [0, 1, 2, 4, 7, 5, 6, 3]
    modified = [7, 1, 2, 4, 0, 5, 6, 3]
    classes = [[31, 47], [3, 12, 51, 60], [19, 28, 35, 44]]
    q = [[4, 0, 2], [0, 5, 4], [1, 4, 5]]
    a, b = map(pulled_rows, (patel, modified))
    assert all(a[i] == b[i] for c in classes for i in c)
    assert not compatible(patel) and compatible(modified)
    assert overlap(modified) == [
        [2 * int(i == j and i in (1, 2)) for j in range(4)] for i in range(4)
    ]
    assert quotient(a, classes, q) and quotient(b, classes, q)
    assert charpoly(q) == [1, -14, 47, -26]
    # A transpose convention error on this gate must fail the row check.
    inverse = [modified.index(i) for i in range(8)]
    assert not quotient(pulled_rows(inverse), classes, q)
    print("Both 64-row cubic quotients verified. Active supports coincide.")
    print("Modified partial trace verified. Inverse-gate control rejected.")

    small = [0, 3, 2, 1]
    q0 = [[5, 4, 0], [4, 5, 1], [0, 1, 5]]
    assert compatible(small) and overlap(small) == [[2, 0], [0, 0]]
    assert quotient(pulled_rows(small), [[0, 12], [4, 8], [7, 11]], q0)
    assert charpoly(q0) == multiply([1, -5], [1, -10, 8])
    t = Fraction(3243, 625)
    assert 1 + 8 * ((t - 1) / (t * (t - 2)) + (t + 1) / (t * t - 4)) < t
    assert (t + 4) / 16 == Fraction(5743, 10000)
    print("No-memory 16-row quotient and one-sided rank bound verified")


def cubic(t):
    return ((t - 14) * t + 47) * t - 26


def bracket():
    # f' is positive on [9,infinity). Bisect with integer coefficients.
    a, b = 9 * 10**40, 10 * 10**40
    while b - a > 1:
        mid = (a + b) // 2
        if cubic(Fraction(mid, 10**40)) < 0:
            a = mid
        else:
            b = mid
    lo, hi = Fraction(a, 16 * 10**40), Fraction(b, 16 * 10**40)
    assert cubic(16 * lo) < 0 < cubic(16 * hi)
    assert Fraction(5748151562056304678896, 10**22) < lo
    assert hi < Fraction(5748151562056304678897, 10**22)
    print("Cubic score strictly between", lo, "and", hi)
    return lo, hi


if __name__ == "__main__":
    original_bounds()
    permutation_checks()
    bracket()
