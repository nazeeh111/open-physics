"""Rational checks for 'What can two product words tell us about a Pauli channel?'

Run with Python 3.11 or later. No external packages are needed. Reconstruct the
numbers from the probabilities and fail on a changed strict sign or coefficient.
"""

from fractions import Fraction as F
from itertools import product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Run without -O so the checks are active.")


def channel(p):
    """I, X, Y, Z weights normalized to sum to one."""
    total = sum(p)
    assert min(p) >= 0 and total > 0
    p = tuple(F(z, total) for z in p)
    c = tuple(prod(p[:i] + p[i + 1 :]) for i in range(4))
    C = sum(c)
    lam = tuple(2 * (p[0] + z) - 1 for z in p[1:])
    T = sum(z * z for z in lam)
    assert 16 * C == 1 - T + 2 * prod(lam)
    for i, z in enumerate(lam, 1):
        # C g_j, so the check also applies to ranks one and two.
        scaled = z * (2 * (c[0] + c[i]) - C)
        assert 16 * (C - scaled) == (1 - z * z) * (1 + 2 * z * z - T)
    return p, 16 * C, tuple(z * z for z in lam)


def polynomial_checks():
    # After eliminating p_Z the probability identities have degree at most
    # four in each of the other three variables. A 5 x 5 x 5 grid suffices.
    for x, y, z in product(range(1, 6), repeat=3):
        channel((x, y, z, 17 - x - y - z))

    # Coefficients of R exp(2Rz) F. Each identity below is polynomial in R
    # of degree at most four. Compare on five distinct rational values.
    for R in map(F, range(1, 6)):

        def coefficient(j, R=R):
            return (
                R * (R - 4) * (2 * R) ** j
                + (R + 1) * (2 * R + 2) ** j
                - R * (R + 1) ** j
                + (2 * R if j == 0 else 0)
            ) / factorial(j)

        L = 2 * R**2 - 5 * R - 2
        assert coefficient(0) == (R - 1) ** 2
        assert coefficient(1) == (R - 1) * L
        assert (
            coefficient(2) - L * L / 4
            == R**2 * ((R - F(3, 4)) ** 2 + F(3, 16)) + R / 2 + 1
        )
    print("Probability identities and Taylor coefficients verified by interpolation.")


def powers(weights):
    """Six exact comparisons. A True entry means the test holds."""
    _, delta, squares = channel(weights)
    assert delta > 0  # At least three nonzero probabilities
    result = []
    for u in squares:
        r = 1 - u
        slope = sum(squares) - 1 - u
        # delta >= sqrt(r) * slope
        first = slope <= 0 or delta**2 >= r * slope**2
        # delta >= r*(1-sqrt(r)), or r-delta <= r**(3/2)
        second = r <= delta or (r - delta) ** 2 <= r**3
        result.extend((first, second))
    return result


def rational_cases():
    cases = [
        ((13, 1, 0, 6), F(97, 100), F(3, 98)),
        ((14, 1, 1, 3), F(346, 361), F(13, 2312)),
        ((5, 1, 0, 1), F(50, 49), F(2040, 117649)),
        ((13, 1, 1, 2), F(290, 289), F(81816, 24137569)),
    ]
    assert sum(2 * F(1, 3) ** (2 * j + 1) / (2 * j + 1) for j in range(3)) > F(9, 13)
    for weights, root, bound in cases:
        p, delta, squares = channel(weights)
        assert sum(sorted(squares)[-2:]) == root
        excess = sum(z * z for z in p) - F(1, 2)
        assert excess > 0 and excess**2 > 16 * prod(p)  # no receiver extension
        if root <= 1:
            margin = min((delta - u * (1 - u)) / (1 - u) ** 2 for u in squares)
        else:
            margin = min(delta - u * (1 - u) * (13 + 5 * u) / 18 for u in squares)
        assert margin == bound > 0
        print(
            f"{weights}/{sum(weights)}  two largest squares {root}  "
            f"lower bound on 1-rho {bound}"
        )
    # The rational example from the introduction, and a near-unitary
    # case where both types of test fail on every axis.
    assert powers((3149, 1, 1, 2849)) == [True] * 6
    assert powers((97, 1, 1, 1)) == [False] * 6
    print("All six inequalities hold at (3149,1,1,2849)/6000.")
    print("All six inequalities fail at (97,1,1,1)/100.")


def separation():
    # The following estimates on q use a maximum q0, so they apply
    # throughout 0 < q <= q0. The analytic proof supplies monotonicity.
    q0 = F(1, 2000)
    K = F(15, 2)
    lower = 4 * (1 - F(19, 2) * q0)
    assert (F(763, 100) - K - q0) ** 2 > 4 * K * q0
    assert F(763, 100) - 4 + 4 * q0 < lower
    assert F(763, 200) < lower
    assert F(19, 2) ** 2 * q0 < 1
    assert 2 * (K * q0 + q0**2) < 1
    assert K * q0 / (1 - K * q0) ** 2 < F(1, 16) ** 2
    assert 4 * (1 + q0) / (1 - 2 * q0) - K / 2 < F(257, 1000)

    # Machin's identity and consecutive truncations of the arctangent series.
    def atan(x, terms):
        return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(terms))

    pi_min = 16 * atan(F(1, 5), 4) - 4 * atan(F(1, 239), 5)
    pi_max = 16 * atan(F(1, 5), 5) - 4 * atan(F(1, 239), 4)
    assert F(314, 100) < pi_min < pi_max < F(22, 7)
    D = F(223, 100)
    assert 1 + pi_min**2 / 8 > D
    assert 1 - D / (K + 3 * D) == F(1196, 1419)
    assert 2 * F(22, 7) / K == F(88, 105) < F(9155, 10000) ** 2
    assert 4 * pi_min**2 > 36

    x = F(257, 1000)
    exp_upper = sum(x**j / factorial(j) for j in range(7))
    exp_upper += x**7 / factorial(7) / (1 - x / 8)
    ratio = exp_upper * (F(9155, 10000) * F(1196, 1419) + F(8, 3 * 2**36))
    assert ratio < F(998, 1000)
    print(f"Upper bound on the entropy ratio {ratio} < 0.998.")


if __name__ == "__main__":
    polynomial_checks()
    rational_cases()
    separation()
    print("All exact checks passed.")
