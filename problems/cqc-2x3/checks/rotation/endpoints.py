"""Rational endpoint checks for the variance estimate."""

from fractions import Fraction as F


def check(ok):
    if not ok:
        raise ArithmeticError("angular endpoint")


def main():
    # h is the maximum distance between two x coordinates in one cell.
    lo, hi, h = F(3975, 10000), F(4575, 10000), F(65, 10000)
    check(2 * hi * h < (1 - hi**2) / 100)
    check(1 - lo**2 < F(92, 100) ** 2)
    check(lo**2 > F(4, 10) ** 2 * (1 - lo**2))
    check(hi**2 < F(515, 1000) ** 2 * (1 - hi**2))
    check((1 - lo) / (1 + lo) < F(60, 91) ** 2)
    w = F(1, 5)
    c = (F(92, 100) * (1 - w**2) - lo * 2 * w) / (1 + w**2)
    check(c < F(7, 10))
    for left, right, bound in [(-1, w, 1), (w, F(3, 10), F(7, 10))]:
        cap = max(abs(left + F(4, 10)), abs(right + F(515, 1000)))
        check(4 * bound**2 + 11 * cap**2 < F(99, 10))
    b = F(1455, 1000)
    check(4 * (11 - b**2) > (4 * b) ** 2)
    for scale in [10000, 50000]:
        check(F(99, 10) / (10 * scale) == F(99, 100) / scale)
        check(F(20, 10 * scale) == F(2, scale))
    print("Corner ratios, angular cases and both variance constants passed.")


if __name__ == "__main__":
    main()
