"""Exact checks for the variance reduction. No imports from a solver or earlier study."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


def require(condition, *state):
    if not condition:
        raise ValueError(state)


def partitions(n, largest):
    if n == 0:
        yield ()
    for j in range(min(n, largest), 0, -1):
        for tail in partitions(n - j, j):
            yield (j, *tail)


def p(q):
    return F((q - 1) ** (q - 1), q**q)


def d(q):
    return F(4 * (q - 2) ** (q - 2), q**q)


@cache
def row(q, a, b, t):
    return t ** (2 * (q - a - b)) * (1 - t) ** (2 * a) * (1 + t) ** (2 * b)


@cache
def signal(q, m, t):
    return (t ** (2 * q - 1) * (1 - t * t) / p(q)) ** (2 * m)


def direct(q, m, pair, spectrum, limit=False):
    """Add a continuum of vanishing atoms of missing mass only for the diffuse test."""
    rest = 1 - sum(spectrum)
    require(0 <= rest <= 1 and (not rest or limit), spectrum)
    terms = ((0, 0, 1), (1, 1, d(q))) if pair else ((0, 1, 4), (1, 0, 4))
    cost = (prod(z for a, b, z in terms) / p(q) ** 2) ** m
    s = F(1)
    for a, b, z in terms:
        total = rest * row(q, a, b, F(0)) + sum(t * row(q, a, b, t) for t in spectrum)
        s *= (total / z) ** m
    target = sum(signal(q, m, t) for t in spectrum)
    return cost * cost * s - target * target


def reduction():
    k = several = strict = 0
    spectra = tuple(tuple(F(t, 15) for t in rows) for rows in partitions(15, 15))
    require(len(spectra) == 176)
    for q, m, pair, xs in product([2, 3, 4, 6, 13], [1, 2, 5], [False, True], spectra):
        old = direct(q, m, pair, xs)
        if pair and q == 2:
            x = xs[0] if F(7, 10) < xs[0] < F(7, 8) else F(4, 5)
            new = direct(q, m, pair, (x,), limit=True)
            require(new > old, "diffuse", xs, m)
            several += 1
        else:
            x = max(xs[0], F(1, 2))
            new = direct(q, m, pair, (x, 1 - x))
            require((new == old) == (len(xs) <= 2) and new >= old, q, m, pair, xs)
        strict += int(new > old)
        k += 1
    print(k, "finite-state comparisons,", strict, "strict,", several, "diffuse limits")


def localized():
    b3 = 4 * F(3, 5) ** 10 * F(16, 25) ** 2 / (F(2, 3) * p(3) ** 2)
    require(b3 < F(7, 10) and F(2, 3) * d(3) / p(3) ** 2 == F(9, 2))
    b4 = 4 * F(3, 5) ** 14 * F(16, 25) ** 2 / (F(3, 4) * F(1, 12) ** 2)
    require(b4 < F(1, 4) and F(3, 5) ** 4 * F(5, 4) ** 2 < 1)
    x = F(7, 8)
    require(x**5 * (1 - 2 * x**3 + x**5) < F(9, 100))
    require(x * (1 - x) * (1 + x) ** 2 > F(3, 8))
    require((1 - x) * (1 + x) ** 2 / (16 * x**3) > F(1, 25))
    require(256 * (F(94464, 1000000) - F(9, 100)) > 1)
    z = F(2, 3)
    require((1 + z**7) * (1 + z * F(7, 8) ** 2) < F(8, 5))
    require((1 + z**9) * (1 + z**3 * F(7, 8) ** 2) < F(3, 2))
    require((1 + F(3, 7) ** 5) * (1 + F(8, 3)) < 4)
    print("Localization and defect constants passed")


def affine():
    # Exercise the sharp two-pool inequality, including negative coefficients.
    n = 0
    for r, v, t, a, b, f in product(
        (1, 2, 6), (1, 41), (0, 1), (-4, 0, F(1, 3), 1, 3), (-11, 4), (F(1, 3), F(7, 8))
    ):
        g = 1 - f
        c, e = (1 - f * a) / g, -f * b / g
        complement = F(4) ** r
        risk = (
            f * (a * a * v + (a * t + b) ** 2)
            + g * (c * c * complement * v + (c * t + e) ** 2)
            - t**2
        )
        require(risk >= v / (f + g / complement) > v, r, v, t, a, b, f)
        n += 1
    print(n, "affine lower-bound comparisons")


if __name__ == "__main__":
    localized()
    reduction()
    affine()
