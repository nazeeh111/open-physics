"""Rational checks for the constants in Sections 2 through 5.

Every decimal is parsed as a rational. The square root comparisons
use upper/lower rational enclosures, proved by squaring.
"""

from fractions import Fraction as F


def check(p, name):
    if not p:
        raise ValueError(name)


def moments():
    kappa = F(107, 500)
    check((1 - kappa) * F("1.13") ** 2 > 1, "exchanged deviation")
    check((30 - 18) ** 2 > 2 * 8**2, "discarded coordinate")
    check(F("9.5") ** 2 > 90 and F("1.75") ** 2 > 3, "radicals")
    a = F("9.5") + 1 + F("1.75")
    b = (F("1.75") + 3) / 2
    check(13**2 - 13 * a - b > 0 and 2 * 13 - a > 0, "positive root")
    check(9 * (13**2 + 3) < 40**2, "product of moments")
    check(40**2 < 3 * 24**2, "normalized deviation")
    print("Moment and tangent comparison constants verified.")


def ratios():
    # 2 sqrt(7/9) <= 1.77. The coefficient includes sqrt(1.13).
    check(F("1.77") ** 2 > F(28, 9), "root recovery")
    check(F("3.77") ** 2 * F("1.13") < F("4.1") ** 2, "square root coefficient")
    check(F("1.13") + 25 <= 27, "linear coefficient")
    check((1 - F(4, 27) - F(25, 360)) ** 2 > F(16, 27), "first ratio")
    check(F(27, 4) / 360 == F(3, 160), "second threshold")
    # 81/160 + (41/10) sqrt(3/(160 sqrt(2))) < 1.
    check((1 - F(81, 160)) ** 4 * 2 > F("4.1") ** 4 * F(3, 160) ** 2, "second ratio")
    print("Both contradiction inequalities verified, including mu=1/2.")


def perturb(sig=F(1, 500000)):
    d = F(1, 400)
    m = F(17, 25)
    k = F(107, 500)
    check(0 <= sig < d, "support block")
    check(F(3, 2) * 2 * F(1, 10**6) ** 2 <= sig**2, "probability band")
    check((1 - 2 * sig) / 3 > F(360, 630) ** 2, "minimum Q weight")
    check((m + d) / (1 + 2 * d) <= m, "small-side uniform hypothesis")
    for r in (F(1, 3), m):
        check(1 / r + 2 / (1 - r) < 8, "sum of reciprocal weights")
    h = F(8, 6) / d / (1 - (sig / d) ** 2)
    check(h < 534, "extra metric cost")
    trunc = F(".99999")
    check(1 - 2 * sig >= trunc**2, "radical truncation")
    u = 630 * sig
    check(trunc > 2 * u, "centering")
    lo = F(5, 23) / (1 + 2 * d) * (trunc - 2 * u) ** 2
    hi = k + 534 * u**2
    check(hi < F(".215") < lo, "small-side separation")
    print("Small side, lower", lo, "upper", hi)
    # The large-side perturbation may have rank zero or one.
    check(2 * sig * (sig / 2) == sig**2, "rank one")
    check((m + 2 * sig) / (1 + F(5, 2) * sig) >= m, "large-side uniform hypothesis")
    check(2 / m <= 4 and F(1, 2) / F(".15") <= 4, "R weight increase")
    check(F(5, 23) / (1 + 4 * sig) - k > F(".003"), "crossed variance")
    edge = F(".09")
    check((3 * m - 1) / 2 - (1 + 2 * sig) / 3 > 2 * edge, "two edges")
    low = edge**2 / (1 + 2 * sig)
    high = F("4.5") * sig * k / F(".003")
    check(low > high, "large-side separation")
    print("Large side, lower", low, "upper", high)


def path():
    # The difference of the path and centered energies equals
    # (u-2v+w)^2/3. Compare diagonal coefficients and polarize.
    def energies(a, b, c):
        mean = F(a + b + c, 3)
        return (a - b) ** 2 + (b - c) ** 2 - sum((x - mean) ** 2 for x in (a, b, c)), F(
            (a - 2 * b + c) ** 2, 3
        )

    for i in range(3):
        for j in range(i + 1):
            u, v = energies(*(int(t == i) + int(t == j) for t in range(3)))
            check(u == v, "path polarization")


if __name__ == "__main__":
    moments()
    ratios()
    perturb()
    path()
    print("Both perturbations and the three-vertex path identity verified.")
