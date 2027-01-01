"""Exact degree-two transition at the cubic endpoint.

Run python3 -I -B boundary.py. The only local dependency is check.py.
"""

from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without Python optimization to enable the certificates.")

proof = run_path(str(Path(__file__).with_name("check.py")))
I, t = proof["Interval"], proof["CUBIC"]
p = proof["probabilities"](t)
A = p[0]
nu = A * (1 - A)
labels = range(4)
swap = (0, 2, 1, 3)


def matrix(x, z, r, mass):
    y = r - x - 2 * z
    h = (mass / 2 - r) / 2 - z
    return ((x, y, z, z), (y, x, z, z), (z, z, h, h), (z, z, h, h))


def moments(n, rows):
    """Four Gram coefficients for the inactive expansion through order three."""
    zero = matrix(*([I(0)] * 4))
    rows = [*rows, zero, zero]
    ell = [list(map(sum, M)) for M in rows]
    m = list(map(sum, ell))
    q = [[M[i][0] - A * v[i] for i in labels] for M, v in zip(rows, ell)]
    j = [2 * (v[0] - A * u) for v, u in zip(ell, m)]
    k = [M[0][0] - 2 * A * v[0] + A**2 * u for M, v, u in zip(rows, ell, m)]
    lam = d = c = e = I(0)
    for h in range(4):
        scale = nu**h if h else I(1)
        M = rows[h]
        lam += comb(n - 2, h) * scale * sum(
            M[a][b] ** 2 / (p[a] * p[b]) for a, b in product(labels, repeat=2)
        )
        d += comb(n - 2, h) * scale * sum(
            M[a][b] * M[swap[a]][swap[b]] / (p[a] * p[b])
            for a, b in product(labels, repeat=2)
        )
        c += comb(n - 3, h) * scale * sum(
            (ell[h][i] ** 2 + 2 * q[h][i] * ell[h + 1][i] + q[h + 1][i] ** 2) / p[i]
            for i in labels
        )
        e += comb(n - 4, h) * scale * (
            m[h] ** 2 + 2 * j[h] * m[h + 1] + 2 * k[h] * m[h + 2]
            + j[h + 1] ** 2 + 2 * k[h + 1] * j[h + 2] + k[h + 2] ** 2
        )
    return [v * t**4 for v in (lam, d, c, e)]


def existence():
    data = (
        (-8180, 32356, 333370, 1000000),
        (-1670, 1, -2169, 0),
        (-43, 21, -58, 152),
        (-1, 1, 6, 25),
    )
    rows = [matrix(*(I(v) / 10**6 for v in row)) for row in data]
    assert [(sum(map(sum, M)).lo, sum(map(sum, M)).hi) for M in rows[:2]] == [(1, 1), (0, 0)]
    lam, d, c, e = moments(136, rows)
    eps = e - t**4
    eps.inside("2.457e-6", "2.458e-6")
    bound = (lam + 67 * eps).hi + 4 * (d - t**2 + 67 * eps).abs_upper()
    bound += 268 * (c - t**2 + 33 * eps).abs_upper()
    assert bound < I("0.999967").lo
    print("136 sites: adjusted coefficient below 0.999967")


def score(values):
    x, z, r, a, b, c, s, u, v = map(I, values)
    ell = (s, s, u / 2 - s, u / 2 - s)
    rows = [
        matrix(x, z, r, I(1)),
        matrix(a, b, c, I(0)),
        [[ell[i] * p[j] + ell[j] * p[i] - u * p[i] * p[j] for j in labels] for i in labels],
        [[v * p[i] * p[j] for j in labels] for i in labels],
    ]
    lam, d, c, e = moments(137, rows)
    return (
        lam - 1 + I("0.694") * (2 * (d - t**2) + 201 * (e - t**4))
        + I("0.129") * (270 * (c - t**2) + 9045 * (e - t**4))
    )


def obstruction():
    basis = [[int(i == j) for j in range(9)] for i in range(9)]
    zero = score([0] * 9)
    pos = list(map(score, basis))
    neg = [score([-x for x in row]) for row in basis]
    M = [[I(0)] * 10 for _ in range(10)]
    M[9][9] = zero
    for i, row in enumerate(basis):
        M[i][i] = (pos[i] + neg[i]) / 2 - zero
        M[i][9] = M[9][i] = (pos[i] - neg[i]) / 4
        for j in range(i):
            both = score([a + b for a, b in zip(row, basis[j])])
            M[i][j] = M[j][i] = (both + zero - pos[i] - pos[j]) / 2
    bounds = (39, 180, 304, 1072, 5417, 7407, 91540, 56832, 245385, "1.338e-5")
    for i, lower in enumerate(bounds):
        assert M[i][i].lo > I(lower).hi, (i, M[i][i])
        for j, k in product(range(i + 1, 10), repeat=2):
            M[j][k] -= M[j][i] * M[i][k] / M[i][i]
    print("137 sites: minimum obstruction above 0.00001338")


if __name__ == "__main__":
    proof["check_thresholds"]()
    existence()
    obstruction()
