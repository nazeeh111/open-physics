"""Estimate the spectral window from the longest row of one Schur label.

The two coins arguments supply 48 independent fair bits, as two independent
uniform integers between 0 and 2**24 - 1.  Use --coins for reproducibility.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from secrets import randbits

from row_mass import f, require

N = 1_693_300
COIN = 1 << 24
COEFF = (26, -3734, -190, -92)


def response(t):
    u = (100 * t - 50) / 29
    if abs(u) >= 1:
        return t
    poly = sum(c * u**j for j, c in enumerate(COEFF))
    return t + (1 - u**8) ** 2 * poly / 10**6


def rule(y):
    if y <= 0 or y >= 1:
        return y * 0
    t = f(y)
    return response(t) if y >= Q(97, 100) else t


def estimate(row, left, right):
    require(type(row) is int and 1 <= row <= N, "row out of range")
    require(all(type(x) is int and 0 <= x < COIN for x in (left, right)), "coin out of range")
    return rule(Q((row - 1) * COIN + left + right + 1, COIN * N))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("row", type=int)
    parser.add_argument("--coins", nargs=2, type=int)
    args = parser.parse_args()
    pair = args.coins or [randbits(24), randbits(24)]
    v = estimate(args.row, *pair)
    scale = 10**18
    print("N", N, "row", args.row, "coins", *pair)
    print("Estimate rounded down in units of 10^-18", v.numerator * scale // v.denominator)


if __name__ == "__main__":
    main()
