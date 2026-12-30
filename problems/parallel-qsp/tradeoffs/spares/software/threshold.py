"""Exact threshold decisions for signed products with extra linear slots.

Use Python 3.12 or later. No numerical packages. A pair (a,b) represents
a + b sqrt(2). Bareiss elimination uses only integers in this field basis.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import comb
import re

ZERO = (0, 0)
ONE = (1, 0)
RHO = (3, -2)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def tolerance(t):
    if isinstance(t, str):
        require(0 < len(t) <= 128, "error token size")
        require(re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", t) is not None,
                "use an integer, decimal or fraction")
        t = Q(t)
    require(type(t) in (int, Q) and 0 <= t <= 1 and t.denominator.bit_length() <= 480,
            "error must be an exact rational in [0,1]")
    return Q(t)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(x, y):
    return x[0] * y[0] + 2 * x[1] * y[1], x[1] * y[0] + x[0] * y[1]


def scale(c, x):
    return c * x[0], c * x[1]


def divide(x, y):
    a, b = y
    c, d = mul(x, (a, -b))
    n = a * a - 2 * b * b
    require(n != 0 and c % n == 0 and d % n == 0, "Bareiss division")
    return c // n, d // n


def sign(x):
    a, b = x
    if a == 0 or a * a < 2 * b * b:
        return (b > 0) - (b < 0)
    return (a > 0) - (a < 0)


@cache
def gram(s):
    """Gram matrix of the rows of the Toeplitz matrix for 2f."""
    require(type(s) is int and 0 <= s <= 24, "use 0 to 24 spare slots")
    powers = [ONE]
    for _ in range(s):
        powers.append(mul(powers[-1], scale(-1, RHO)))
    den = [scale(comb(s, j), v) for j, v in enumerate(powers)]
    coeff = []
    for j, base in enumerate(reversed(den)):
        z = base
        for i in range(j):
            z = sub(z, mul(den[j - i], coeff[i]))
        coeff.append(z)
    out = []
    for j in range(s + 1):
        row = []
        for k in range(j + 1):
            z = ZERO
            for m in range(k + 1):
                z = add(z, mul(coeff[j - m], coeff[k - m]))
            row.append(z)
        out.append(tuple(row))
    return tuple(out)


def level(s, delta):
    """Number of thresholds d_j, j>=1, no larger than delta."""
    require(type(s) is int and 0 <= s <= 24, "use 0 to 24 spare slots")
    d = tolerance(delta)
    if d >= Q(1, 2):
        return s + 1
    a, b = 4 * d.numerator**2, d.denominator**2
    rows = [[sub((a * int(i == j), 0), scale(b, z))
             for j, z in enumerate(row)] for i, row in enumerate(gram(s))]
    previous = ONE
    for j in range(s + 1):
        pivot = rows[j][j]
        if sign(pivot) < 0:
            return j
        if pivot == ZERO:
            return j + 1
        for p in range(j + 1, s + 1):
            for q in range(j + 1, p + 1):
                rows[p][q] = divide(sub(mul(pivot, rows[p][q]),
                                        mul(rows[p][j], rows[q][j])), previous)
        previous = pivot
    raise ValueError("missing last threshold")


def bracket(s, j, bits=48):
    """Return rational endpoints enclosing d_j, with width at most 2^-bits."""
    require(type(s) is int and 0 <= s <= 24, "use 0 to 24 spare slots")
    require(type(j) is int and 0 <= j <= s + 1, "index")
    require(type(bits) is int and 2 <= bits <= 192, "use 2 to 192 bits")
    if j == 0 or j == s + 1:
        return (Q(int(j != 0), 2),) * 2
    lo, hi, den = 0, 1 << (bits - 1), 1 << bits
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if level(s, Q(mid, den)) < j:
            lo = mid
        else:
            hi = mid
    return Q(lo, den), Q(hi, den)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("spares", type=int)
    parser.add_argument("--bits", type=int, default=48)
    parser.add_argument("--index", type=int)
    parser.add_argument("--error")
    opt = parser.parse_args()
    s = opt.spares
    require(0 <= s <= 24, "use 0 to 24 spare slots")
    if opt.error is not None:
        print("Level", level(s, opt.error))
    indices = range(1, s + 2) if opt.index is None else [opt.index]
    for j in indices:
        print("Threshold", j, "between", *bracket(s, j, opt.bits))


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
