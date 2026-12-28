"""Exact checks for the endpoint lower bounds. Run python3 -BSO lower.py."""

from fractions import Fraction as F
from math import factorial


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def exponential(x):
    """Bracket exp(x) by degree 40 and a geometric bound on its tail."""
    x = F(x)
    check(0 <= x <= 4, "exponential argument")
    lower = sum(x**j / factorial(j) for j in range(41))
    tail = x**41 / (factorial(41) * (1 - x / 42))
    return lower, lower + tail


def fixed_width():
    lo, hi = F("1.199678640257733"), F("1.199678640257734")
    check((lo - 1) * exponential(2 * lo)[1] < lo + 1, "lower lambda")
    check((hi - 1) * exponential(2 * hi)[0] > hi + 1, "upper lambda")
    left, right = F("0.81002735209790"), F("0.81002735209800")
    j_low = left**2 + 1 - hi**2
    j_high = right**2 + 1 - lo**2
    check(0 < j_low < j_high < F("0.22"), "quadratic norm")
    check(
        (left**2 + 1 - lo**2) * exponential(1 + left + hi)[1] < 2 * (lo + 1),
        "lower quadratic center",
    )
    check(
        (right**2 + 1 - hi**2) * exponential(1 + right + lo)[0] > 2 * (hi + 1),
        "upper quadratic center",
    )
    check((right - F(1, 5)) ** 2 < lo**2 - 1, "small root")
    check((F(7, 5) - left) ** 2 < lo**2 - 1, "large root lower bound")
    check(hi**2 - 1 < (F(3, 2) - right) ** 2, "large root upper bound")
    e_lo, e_hi = exponential(1)
    check(
        F("3.68343057") ** 2 * e_hi * j_high < 8 < F("3.68343058") ** 2 * e_lo * j_low,
        "two-factor constant",
    )
    check(exponential(F(5, 4))[1] < 4, "omega exceeds 1/4")
    check(
        e_hi < F(11, 4) and F(1, 4) > F(2, 5) * e_hi * j_high, "comparison with two locations"
    )
    check(3 < F(7, 5) * e_lo and exponential(F(6, 5))[1] < 5, "weighted singleton tests")
    print("3.68343057 < sqrt(8/(e J)) < 3.68343058.")
    print("The four-location constant exceeds the two-location constant.")


def table():
    # pi/4 = arctan(1/2) + arctan(1/3). Six terms give lower bounds.
    pi_lower = F("3.14")
    check(
        4
        * sum(
            (-1) ** j * x ** (2 * j + 1) / (2 * j + 1)
            for x in (F(1, 2), F(1, 3))
            for j in range(6)
        )
        > pi_lower,
        "lower bound on pi",
    )
    ell, join, tau = F("0.064"), F("0.280"), F("0.345")
    check(tau * exponential(1 + ell)[1] < 1, "lower support edge")
    alpha, beta = F(24, 25), F(23, 50)
    check(tau < 3 * beta / 2, "convexity interval")
    mid = [F(a, 10000) for a in (455, 1121, 1610, 1998, 2317, 2586)]
    end = [F(a, 10000) for a in (2634, 1997, 1423, 903, 431, 0)]
    width_m, width_t = (join - ell) / len(mid), (tau - join) / (len(end) - 1)

    def entry(x, multiplier, cap):
        # Verify multiplier * (sqrt(a) + sqrt(b)) <= cap * pi_lower.
        a, b = 2 * alpha / x - 1, 2 * beta / x - 1
        check(min(a, b, multiplier, cap) >= 0, "signs in the table")
        remainder = (cap * pi_lower) ** 2 - multiplier**2 * (a + b)
        check(
            remainder >= 0 and remainder**2 >= 4 * a * b * multiplier**4,
            f"upper bound at {x}",
        )

    for i, cap in enumerate(mid):
        x = ell + (i + F(1, 2)) * width_m
        entry(x, x - ell, cap)
    for i, cap in enumerate(end):
        x = join + i * width_t
        entry(x, (tau / x - x / tau) / 2, cap)
    upper = width_m * sum(mid) + width_t * (sum(end) - (end[0] + end[-1]) / 2)
    check(upper == F("0.0442055") < F("0.04425"), "integral bound")
    print("All twelve entries pass. The integral is at most 0.0442055.")


def base(beta, tau, loss, target):
    # Raise the claimed base to the 25th power, clearing all exponents.
    alpha = beta + F(1, 2)
    powers = (100 * beta, 50 * beta, 50 * alpha)
    check(all(p.denominator == 1 for p in powers), "integral exponents")
    i, j, k = map(int, powers)
    x = 1 + 4 * beta - 4 * loss
    lower = (4 * exponential(x)[0]) ** 25 * (2 * tau) ** i
    check(lower > F(target) ** 25 * beta**j * alpha**k, f"base above {target}")
    print(f"The base exceeds {target} for beta = {beta} and tau = {tau}.")


def main():
    fixed_width()
    check(F("0.345") * exponential(F(3, 4))[1] < F(3, 4), "probe with two or more roots")
    check(F("0.2784") * exponential(1 + F("0.2784"))[1] < 1, "uniform singleton bound")
    base(F(9, 25), F("0.2784"), F(0), "53.4")
    table()
    base(F(23, 50), F("0.345"), F("0.04425"), "64.02")


if __name__ == "__main__":
    main()
