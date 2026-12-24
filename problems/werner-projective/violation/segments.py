"""A bound for a continuous interval of pole moments from pairs of prices."""

from fractions import Fraction as F

from geometry import S, require
from moments import floor
from spectral import positive


def matrix(z, law, pay, mean, s):
    n = len(z)
    v = [F(x, S) for x in law["gamma"]]
    h = [a - b * F(t, S) for a, b, t in zip(pay, v, law["weights"], strict=True)]
    a = F(law["center"], S)
    d = F(law["excess"], S)
    mu = F(law["lagrange"], S)
    require(a > 0 and d > 0 and mu >= 0, "tangent")
    h = [
        v - mu * (1 - d * (2 / a - s / (a * a))) * t for v, t in zip(h, z, strict=True)
    ]
    return [
        [
            s * (v[i] * (i == j) - mean[i][j]) + z[i] * h[j] + z[j] * h[i]
            for j in range(n)
        ]
        for i in range(n)
    ]


def midpoint(A, B):
    return [
        [(x + y) / 2 for x, y in zip(a, b, strict=True)]
        for a, b in zip(A, B, strict=True)
    ]


def controls(u, v, s, t):
    a = matrix(*u, s)
    b = midpoint(matrix(*u, t), matrix(*v, s))
    c = matrix(*v, t)
    return a, b, c


def split(triple):
    a, b, c = triple
    x, y = midpoint(a, b), midpoint(b, c)
    z = midpoint(x, y)
    return (a, x, z), (z, y, c)


def leaf(controls, N):
    n = len(controls)
    require(len(N) == n and all(len(a) == n for a in N), "balance matrix")
    require(all(type(k) is int and k >= 0 for a in N for k in a), "price sign")
    Z = [
        [
            floor(S * x) - y - int(i == j) * n
            for j, (x, y) in enumerate(zip(a, b, strict=True))
        ]
        for i, (a, b) in enumerate(zip(controls, N, strict=True))
    ]
    return positive(Z, "mean coefficient")


def inspect(tree, triple, depth=0):
    require(depth <= 24 and isinstance(tree, list), "subdivision")
    if len(tree) == 2:
        return sum(
            inspect(child, t, depth + 1)
            for child, t in zip(tree, split(triple), strict=True)
        )
    require(len(tree) == 3, "three coefficients")
    for t, n in zip(triple, tree, strict=True):
        leaf(t, n)
    return 1
