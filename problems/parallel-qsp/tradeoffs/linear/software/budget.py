"""Bound the gap 1/2 - delta_M(k) for a rational norm budget.

Use an existing nonconstant certificate at the same width. The parameter
of that record serves only to verify its Chebyshev root brackets. No
generator or floating-point library is used. All bisections are on
monotone bounds, even if a cost is too close to the prescribed budget
to decide an exact comparison.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from re import fullmatch

import verify


def budget(text):
    if len(text) > 256 or not fullmatch(r"(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[0-9]+)", text):
        raise ValueError("use a nonnegative decimal or a fraction")
    return F(text)


def interval(doc, limit, width=None):
    info = verify.check(doc, width=width)
    verify.require(type(limit) in (int, F) and limit >= 0, "invalid budget")
    square = F(limit) ** 2
    if square <= F(1, 2):
        return square - F(1, 2), square - F(1, 2)
    verify.require(info["model"] != "constant", "supply a certificate with cosine brackets")
    k = info["width"]
    bits = min(96, doc["bits"])
    unit = 1 << bits
    shift = doc["bits"] - bits
    left = [r >> shift for r in doc["cosine"]]
    right = [r + 1 for r in left]

    def largest_ok(roots):
        def fits(j):
            base = unit * unit + j * j
            num = base if k % 2 else 1
            for t in roots:
                num *= (base + 2 * j * t) ** 2
            den = 2 * (unit ** (4 * k) + j ** (4 * k))
            return num * num * square.denominator <= den * square.numerator

        if fits(unit):
            return unit
        lo, hi = 0, unit
        while hi - lo > 1:
            middle = (lo + hi) // 2
            if fits(middle):
                lo = middle
            else:
                hi = middle
        verify.require(fits(lo) and not fits(hi), "inversion bracket")
        return lo

    def gap(j):
        a, b = j ** (2 * k), unit ** (2 * k)
        return F(a * b, a * a + b * b)

    lo = largest_ok(right)
    hi = min(unit, largest_ok(left) + 1)
    verify.require(0 <= lo <= hi <= unit, "monotone order")
    return gap(lo), gap(hi)


def scientific(bounds, places=11):
    """Use one exponent and outward rounding for both endpoints."""
    a, b = bounds
    expect = max(abs(a), abs(b))
    exponent = 0
    if expect:
        while expect < 1:
            expect *= 10
            exponent -= 1
    scale = 10 ** (places - exponent)
    lo = a.numerator * scale // a.denominator
    hi = -((-b.numerator * scale) // b.denominator)

    def signed(n):
        return ("-" if n < 0 else "") + verify.fmt(abs(n), places)

    return f"[{signed(lo)}, {signed(hi)}] * 10^({exponent})"


def main():
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("certificate", type=Path)
    cli.add_argument("--width", type=int, help="bind the width")
    cli.add_argument("--budget", required=True, help="norm product M, not its square")
    ns = cli.parse_args()
    try:
        doc = verify.read(ns.certificate)
        limit = budget(ns.budget)
        gap = interval(doc, limit, ns.width)
        print("Width", doc["width"], "norm budget", limit)
        print("Gap 1/2 - minimum error", scientific(gap))
    except (ValueError, ArithmeticError, OSError, RecursionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
