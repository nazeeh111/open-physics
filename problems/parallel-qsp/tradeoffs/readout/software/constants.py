"""Rational checks for the explicit inequalities at q >= 100.

The paper supplies the factorization, derivative estimates and monotonicity.
These checks verify the numerical endpoints and geometric tail margins.
"""

from fractions import Fraction as F
from math import factorial


def need(cond, name):
    if not cond:
        raise ArithmeticError(name)


def exponential(x):
    """Bounds for exp(x) at a nonnegative rational argument x <= 4."""
    need(0 <= x <= 4, "exp range")
    n = 32
    lo = sum(x**i / factorial(i) for i in range(n))
    return lo, lo + x**n / factorial(n) / (1 - x / (n + 1))


def check():
    q = 100
    low, high = F(49, 100), F(56, 100)
    e = exponential(F(1))[1]
    need(F(4) * e * 2 / exponential(F(398, 100))[0] < F(99, 100), "localization")
    need(8 * F(21, 10 * q) ** (2 * q - 5) < F(1, q**12), "superlocalization")
    u = F(1, 2) + F(6, 100 * q * q)
    need(2 * u - 1 + u / (q - u) < F(51, 100 * q), "near-peak z")
    need(exponential(F(102, 100))[1] < 3, "scaled row tail")
    need(F(q, 2 * q + 1) > low and F(1, 2) + F(6, 100) <= high, "probe endpoints")
    need(1 / high**2 > 3, "curvature lower")
    need(
        1 / low**2 + 2 * q / (q - high) ** 2 + 1 / (2 * q - high) ** 2 < F(43, 10),
        "curvature upper",
    )
    need(1 / exponential(F(43, 10) * F(6, 100) ** 2 / 2)[1] > F(992, 1000), "leading mass")
    need(F(992, 1000) * F(6, 100) - F(1, 1000) > F(58, 1000), "signal slope")
    z = high / (q - high)
    need(z < F(57, 100 * q) and 1 / low + 1 / (q - high) < F(21, 10), "relative derivative")
    need(2 * q / (q - high) ** 2 < F(21, 1000), "angle derivative")
    h0 = F(57, 100 * q) ** (2 * q - 5)
    need(q * q * h0 < F(1, 10**100) and q**4 * h0 < 1, "preferred rows")
    R = low * exponential(F(1) - F(2, q))[0]
    need(R > F(13, 10) and (2 + z) ** 2 / R < F(16, 5), "nonpreferred rows")
    need(exponential((2 * q + 1) * high / (q - high))[1] < 4, "leading denominator")
    tail = F(224, 100 * q) * max(F(10, 13) ** (q // 2), F(896, 100 * q) ** q)
    h = F(1, 1600 * q * q)
    need(tail < h, "second coordinate")
    need(F(q + 1, q) ** 2 < F(13, 10), "tail decreases after 100")
    need(F(4, 5) + h < F(81, 100), "row contraction")
    for l in range(1, 14):
        need((F(21, 20) * l) ** 2 * F(4, 5) ** l < F(7, 2) ** 2, "leading derivative")
        need(l * F(81, 100) ** max(0, l - 2) <= 7, "two marks")
    need(F(14, 13) ** 2 * F(4, 5) < 1 and F(14, 13) * F(81, 100) < 1, "geometric tails")
    need(exponential(h)[1] ** 2 / 4 < F(26, 100), "total success")
    need(exponential(F(3))[1] < 21, "multiplier")
    need(F(42, 1600) * (4 + 7 * h) < F(14, 100), "second moment of index count")
    need(2 * 21 + 200 * F(14, 100) <= 70, "information proxy")
    need(40**2 * 70 / F(74, 100) < 160000, "stopped law")
    need(F(40, 4000) <= F(4, 100) and 40 * F(58, 1000) > 2, "pair displacement")
    need(2 * F(5, 4) * exponential(F(3))[1] + 1 < 52, "upper constant")
    print("Explicit row, information and stopping-time margins checked.")


if __name__ == "__main__":
    check()
