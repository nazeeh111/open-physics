#!/usr/bin/env python3
"""Rational enclosures for Block-diagonal prices in two-copy quantum cloning.

Only the standard library is needed. Decimal endpoints are included as strings
to prevent conversion to a binary approximation.
"""

import re
from fractions import Fraction as F
from pathlib import Path


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def derivative(z, p, l):
    b = 3 - 6 / p
    return (
        3 * l
        - (24 / p + (6 + 9 / p) * l) * z
        - 27 * l * z**2 / p
        - (24 * b / p + 3 * l * (9 + b) / 2) * z**3
        - 9 * l * (3 + b) * z**4 / 2
    )


def formula(z, p, l):
    d = 1 + 3 * z * z
    c = 1 - 6 * z * z / (p * d)
    a = 3 * (1 + z) ** 2 / (4 * d)
    dc = -12 * z / (p * d**2)
    da = 3 * (1 + z) * (1 - 3 * z) / (2 * d**2)
    require(
        ((2 * c + l * a) * dc + l * (1 + c) * da) * d**3 == derivative(z, p, l),
        "derivative identity",
    )
    return c, a


def enclose(p, s):
    p = F(p)
    l = 4 / (s - 1)
    u, v = F(0), F(1, 3)
    for _ in range(66):
        z = (u + v) / 2
        if derivative(z, p, l) >= 0:
            u = z
        else:
            v = z
    require(derivative(u, p, l) >= 0 >= derivative(v, p, l), "optimizer")
    cu, au = formula(u, p, l)
    cv, av = formula(v, p, l)
    require(0 < cv <= cu and 0 < au <= av, "ordering")
    return cv**2 + l * (1 + cv) * au, cu**2 + l * (1 + cu) * av


def cube(x):
    return x**3 - 2 * x * x - 17 * x + 2


def bracket(value):
    lo = F(value)
    return lo, lo + F(1, 10 ** len(value.split(".")[1]))


def three_cycle():
    a, b = bracket("5.197042499290087")
    require(cube(a) < 0 < cube(b), "three-cycle root")
    require(F(".952") < 4 / (b - 1) < 4 / (a - 1) < F(".954"), "coupling")
    return a, b


def slopes():
    z = F(".18")
    for p in (F(1), F(4)):
        for l in (F(".952"), F(".954")):
            require(derivative(z, p, l) < 0, "uniform optimizer cutoff")
    c, a = formula(z, F("1.9"), F(".952"))
    require(c > F(".9") and a < F(".952"), "coordinate cutoff")
    c = F(".9")
    l = F(".952")
    g = (
        3
        * l
        * l
        * (1 + c) ** 2
        * (1 + z) ** 2
        * (1 - 3 * z) ** 2
        / (32 * (2 * c + l * l) * (1 + 3 * z * z))
    )
    require(g > F(".03"), "slope comparison")
    print("Lower comparison for dF/dp", g)


def matrices(k, z):
    """Check the two Schur ratios and both block coefficients at rational z."""
    c, a = formula(z, F(k), F(1))
    big = (1 + c) / 2
    small = (1 - c) / 2
    # Factor d out of every price and let t be the normalized trace budget.
    ca = 3 * big**2 * (1 + z)
    cb = big * small * (1 + z) / z
    value = 4 * big * a
    require(k * cb + (1 - k * small) * ca / big == value, "dual trace")
    require(3 * big**2 / ca + big * small / cb == 1, "top Schur ratio")
    r = 3 * small**2 / cb + big * small / ca
    require(r == small * (3 * z + F(1, 3)) / (big * (1 + z)) < 1, "second Schur ratio")
    # Each side of the block identity is affine in the trace budget.
    for t in (0, 1):
        rho = t - ca - cb
        mass = (value - t) / (k - 1)
        require(
            (k - 1) * small * ca / big + rho == (k - 1) * (cb - mass), "block identity"
        )
    if k == 2 and z == F(1, 8):
        require(r == F(17, 1179), "binary Schur ratio")
        require(ca == F(27, 8) * big**2 and cb == 9 * big * small, "entry weights")
        lower = three_cycle()[0]
        require(
            2 * lower - 4 * c * c - 8 * (ca + cb) / (lower - 1) > F(".2205"),
            "remaining coefficient",
        )


def main():
    # More points than the degree of the derivative numerator.
    for p in (F(1), F(2), F(3), F(4)):
        for l in (F(0), F(1)):
            for i in range(6):
                formula(F(i, 15), p, l)
    a, b = three_cycle()
    src = Path(__file__).resolve().parents[1] / "paper" / "pinching.tex"
    paper = src.read_text(encoding="utf-8")
    rows = re.findall(r"^([1234]) & ([0-9.]+) & ([0-9.]+)", paper, flags=re.MULTILINE)
    require(len(rows) == 4, "table length")
    for k in (2, 3, 4):
        for i in range(1, 33):
            matrices(k, F(i, 96))
    print("Two Schur ratios and block coefficients checked for 96 examples")
    for p, value in enumerate(
        ("0.5701673357", "0.5750775478", "0.5784521609", "0.5808998152"), 1
    ):
        require(rows[p - 1][0:2] == (str(p), value), "threshold in source")
        lo, hi = bracket(value)
        s0, s1 = 16 * lo - 4, 16 * hi - 4
        require(2 * enclose(p, s0)[0] > s0 and 2 * enclose(p, s1)[1] < s1, "threshold")
        print("Threshold", p, lo, hi)
    u, v = bracket("1.9352894097")
    require(2 * enclose(u, a)[1] < a and 2 * enclose(v, b)[0] > b, "critical weight")
    print("Critical weight", u, v)
    slopes()
    for k, value in enumerate(("0.0075634324", "0.0528657379", "0.0592508770"), 2):
        require(rows[k - 1][2] == value, "trace in source")
        u, v = bracket(value)
        require(
            u < (2 * enclose(k, b)[0] - b) / (k - 1)
            and (2 * enclose(k, a)[1] - a) / (k - 1) < v < F(".06"),
            "correction",
        )
        print("Correction fraction", k, u, v)
    # Three-dimensional instance at z=1/8.
    c0 = F(64, 67)
    g = 2 * c0 - 1
    require(1 - g * g == 3 * F(16, 67) ** 2, "sine")
    w = (1 + (g + 3 * F(16, 67)) / 2) / 2
    require(w == F(243, 268), "half angle")

    def gap(s):
        return 8 / (s - 1) * (1 + c0) * w - s + 2 * c0 * c0

    lo, hi = bracket("0.0070682410")
    require(lo < gap(b) < gap(a) < hi, "off-diagonal entry")
    require(
        8 / (b - 1) * (1 - c0 * c0) * F(45, 32) > F(".015") > 2 * hi, "supporting slope"
    )
    print("Minimum entry for z=1/8", lo, hi)


if __name__ == "__main__":
    main()
