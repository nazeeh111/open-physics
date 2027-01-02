"""Integer and rational checks for asymmetric Pauli noise. Run with assertions on."""

from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("The exact checker needs Python assertions.")


def constants(q_max, k, alpha_den, factor, a, d, gap):
    """Check the whole given interval by monotone rational bounds."""
    assert (1 - q_max) ** 2 >= alpha_den**2 * k * q_max
    assert (1 - q_max) * (1 - F(1, alpha_den)) / 2 >= factor * q_max
    assert F(1, alpha_den) < F(1, 3)
    delta = F(2, alpha_den - 1)
    eta = F(1, factor)
    r = (1 - eta) * (1 - delta) ** 2 / (1 + delta)
    lower = F(4 * factor, factor + 1) * r
    upper = k / (1 - q_max) + 1 + factor * delta**2 / (2 * eta)
    assert lower > a > d > upper
    assert a - d == gap and (a + d) * q_max < 1
    print(f"q <= {q_max}   lower a/q {lower}   upper d/q {upper}")


def line_constraints(p):
    # Three signed means of the physical Pauli labels in order I,X,Y,Z.
    x, z = (0, 1, 1, 0), (0, 0, 1, 1)
    vals = [
        sum(prob * (-1) ** (a * u + b * v) for prob, u, v in zip(p, x, z))
        for a, b in ((1, 0), (0, 1), (1, 1))
    ]
    q = p[1] + p[2]
    alpha, beta = p[0] - p[3], (p[1] - p[2]) / q
    R = 0 if min(p) == 0 else 16 / sum(1 / t for t in p)
    assert vals == [1 - 2 * q, alpha + q * beta, alpha - q * beta]
    gap = sum(v * v for v in vals) - 1
    assert gap == 2 * alpha**2 - 4 * q + (4 + 2 * beta**2) * q**2
    assert gap > 4 * q * (1 - beta**2) >= R


def fixed_laws():
    p = [F(x, 40_000) for x in (20199, 2, 0, 19799)]
    line_constraints(p)
    assert sum(p) == 1 and min(p) == 0
    q = p[1] + p[2]
    assert q == F(1, 20_000) and (p[0] - p[3]) ** 2 == 2 * q
    assert p[0] - p[1] - p[3] > 0
    assert (p[0] - p[1] - p[3]) ** 2 > 4 * p[1] * p[3]
    a, d = 16 * q / 5, 25 * q / 8
    assert a == F(1, 6250) and d == F(1, 6400) and d < 1 - a
    assert (1 - F(1, 4)) ** 2 > F(1, 2) and q / 4 > F(1, 2**17)
    assert 110_000 * a - 17 == F(3, 5)
    print("Three-error-label law and side-register margin > 3r/5 passed.")

    p = [F(x, 550_000_000) for x in (275137475, 49, 1, 274862475)]
    line_constraints(p)
    assert sum(p) == 1 and min(p) > F(1, 2**30)
    q = p[1] + p[2]
    assert q == F(1, 11_000_000) and (p[0] - p[3]) ** 2 == F(11, 4) * q
    assert (p[1] - p[2]) / q == F(24, 25) and 1 - F(24, 25) ** 2 == F(7, 25) ** 2
    assert p[0] > p[3] and F(11, 8) > 1 + F(7, 25)
    a, d = 19 * q / 5, 151 * q / 40
    R = 16 / sum(1 / v for v in p)
    assert d < 1 - a and R <= F(196, 625) * q
    assert 110_000_000 * (a - F(196, 625) * q) - 32 == F(358, 125) > 2
    print("Four-error-label law and side-register margin > 2r passed.")


def polynomial_checks():
    """Use rectangular grids larger than the degrees in each variable."""
    # Choi criterion, degree <= 4 in each square-root parameter.
    for r in product(range(5), repeat=4):
        i, x, y, z = r
        lhs = 2 * sum(t**4 for t in r) - 8 * prod(r) - sum(t**2 for t in r) ** 2
        rhs = (i - x - y - z) * (i - x + y + z) * (i + x - y + z) * (i + x + y - z)
        assert lhs == rhs

    # The binary ratio minus 4st, after clearing denominators and st.
    # Put a = u, b = vz. Degree <= 2 in each parameter.
    for a, b, s in product(range(3), repeat=3):
        t = 1 - s
        U, V = a * s + b * t, a * t + b * s
        assert (a + b) * (U + V) - 4 * U * V == (s - t) ** 2 * (a - b) ** 2

    # K, y and q are rationalized by p+q=1. The last expansion
    # after multiplying by p has degrees 2 and 4 in q and y.
    for q, y in product(range(3), range(5)):
        p = 1 - q
        lhs = (p - q * (1 + y)) ** 2 + 5 * p * q * y**2 - 4 * q**2 * y**4
        rhs = p - q * (1 - y) * (p * (3 + 5 * y) - q * (1 + 2 * y) * (1 + y + 2 * y**2))
        assert lhs == rhs
        assert (3 + 5 * y) * (1 + y) - (1 + 2 * y) * (
            1 + y + 2 * y**2
        ) == 2 + 5 * y + y**2 - 4 * y**3
        assert (3 + y**2) - 2 * (1 + y) == (1 - y) ** 2

    # Twice the middle Gram matrix. Characteristic equation by eigenvectors.
    H = ((2, 0, 1, 1), (0, 2, 1, 1), (1, 1, 2, 0), (1, 1, 0, 2))
    basis = ((1, 1, -1, -1), (1, -1, 0, 0), (0, 0, 1, -1), (1, 1, 1, 1))
    for j, (w, l) in enumerate(zip(basis, (0, 2, 2, 4))):
        assert all(
            sum(u * v for u, v in zip(row, w)) == el * l for row, el in zip(H, w)
        )
        assert all(sum(u * v for u, v in zip(prev, w)) == 0 for prev in basis[:j])
    print("Polynomial identities and the side-register frame spectrum passed.")


if __name__ == "__main__":
    constants(F(1, 10_000), 2, 70, 16, F(16, 5), F(25, 8), F(3, 40))
    constants(F(1, 10**7), F(11, 4), 1500, 64, F(19, 5), F(151, 40), F(1, 40))
    fixed_laws()
    polynomial_checks()
    print("All exact checks passed.")
