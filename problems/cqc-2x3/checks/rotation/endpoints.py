"""Rational endpoint checks for the variance estimate on page nine."""

from fractions import Fraction as F


def check(statement):
    if not statement:
        raise ArithmeticError("angular endpoint")


def main():
    # All monotonic substitutions use nonnegative quantities.
    for lo, hi in [(F(408, 1000), F(411, 1000)), (F(449, 1000), F(451, 1000))]:
        check((1 - hi**2) > F(99, 100) * (1 - lo**2))
        check(1 - lo**2 < F(92, 100) ** 2)
        check(lo**2 > F(4, 10) ** 2 * (1 - lo**2))
        check(hi**2 < F(51, 100) ** 2 * (1 - hi**2))
        check((1 - lo) / (1 + lo) < F(60, 91) ** 2)
    # Check the two rectangles separately, including their shared edge.
    w = F(1, 5)
    c = (F(92, 100) * (1 - w**2) - F(4, 10) * 2 * w) / (1 + w**2)
    check(c < F(7, 10))
    for left, right, bound in [(-1, w, 1), (w, F(3, 10), F(7, 10))]:
        cap = max(abs(left + F(4, 10)), abs(right + F(51, 100)))
        check(4 * bound**2 + 11 * cap**2 < F(99, 10))
    # The form in h and n is positive definite by its leading minors.
    b = F(1451, 1000)
    check(4 * (11 - b**2) > (4 * b) ** 2)
    check(F(99, 10) / 100000 == F(99, 100) / 10000)
    check(F(20, 100000) == F(2, 10000))
    print("Both corner ratios, angular cases and the variance conversion passed.")


if __name__ == "__main__":
    main()
