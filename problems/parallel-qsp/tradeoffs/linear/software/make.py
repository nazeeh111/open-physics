"""Generate a certificate for the linear-factor approximation problem.

The requested error is exact. Root guesses are numerical. Each guess must
pass an integer sign test before it is used. The standalone checker needs
neither these approximations nor this program.
"""

from argparse import ArgumentParser
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from functools import lru_cache
from json import dumps
from math import cos, isqrt, pi, prod
from pathlib import Path
from re import fullmatch

import verify


def must(value, why):
    if not value:
        raise ArithmeticError(why)


def error_input(text):
    if len(text) > 1024 or not fullmatch(r"(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[0-9]+)", text):
        raise ValueError("use a nonnegative decimal or a fraction")
    value = F(text)
    if not 0 <= value <= 1 or value.denominator.bit_length() > 1600:
        raise ValueError("use error in [0,1] and a denominator of at most 1600 bits")
    return value


def exact_T(k, a, bits):
    """Return 2^(k*bits) T_k(a / 2^bits) by doubling."""

    def pair(n):
        if n == 1:
            return a, 2 * a * a - (1 << (2 * bits))
        m = n // 2
        t, u = pair(m)
        odd = 2 * t * u - (a << (2 * m * bits))
        if n % 2:
            return odd, 2 * u * u - (1 << ((2 * m + 2) * bits))
        return 2 * t * t - (1 << (2 * m * bits)), odd

    return pair(k)[0]


def cosine_cell(k, i, bits):
    x = D(cos((2 * i + 1) * pi / (2 * k)))
    for _ in range(12):
        a, b = D(1), x
        da, db = D(0), D(1)
        for _ in range(1, k):
            a, b = b, 2 * x * b - a
            da, db = db, 2 * x * db + 2 * a - da
        x -= b / db
    j = int(x * (1 << bits))
    for left in (j, j - 1, j + 1):
        if left > 0 and exact_T(k, left, bits) * exact_T(k, left + 1, bits) < 0:
            return left
    raise ArithmeticError("could not enclose a Chebyshev zero")


@lru_cache(maxsize=32)
def cells(k, bits):
    with localcontext() as ctx:
        ctx.prec = bits // 3 + 52
        roots = [cosine_cell(k, j, bits) for j in range(k // 2)]
    return tuple(reversed(roots))


def scalar(k, eps, bits):
    """Enclose exp(-acosh(1/c)/(2k)), including the exact endpoint one."""
    unit = 1 << bits
    if not eps:
        return unit
    c = 1 - 2 * eps
    with localcontext() as ctx:
        ctx.prec = bits // 3 + 60
        t = D(c.numerator) / c.denominator
        # Form 1-c^2 exactly before rounding. Subtracting two
        # nearly equal decimals loses the bracket at small errors.
        radicand = 4 * eps * (1 - eps)
        power = t / (1 + (D(radicand.numerator) / radicand.denominator).sqrt())
        v = int((power.ln() / (2 * k)).exp() * unit)

    def sign(x):
        a = x ** (2 * k)
        return (2 * c.denominator * a << (2 * k * bits)) - c.numerator * (
            (1 << (4 * k * bits)) + a * a
        )

    for j in (v, v - 1, v + 1):
        if 0 <= j < unit and sign(j) <= 0 <= sign(j + 1):
            return j
    raise ArithmeticError("could not enclose the contraction")


def product_at(k, unit, points, u):
    num = prod(unit * unit + u * u + 2 * x * u for x in points) ** 2
    if k % 2:
        num *= unit * unit + u * u
    return num * num, 2 * (unit ** (4 * k) + u ** (4 * k))


def rounded(k, eps, bits, roots):
    """Implement a slightly tighter design, allowing for rational rounding."""
    unit = 1 << bits
    reserve = min(eps, 1 - 2 * eps) / (1 << 44)
    v = scalar(k, eps - reserve, bits)
    rows = []
    for x in [*roots, *([0] if k % 2 else [])]:
        y = isqrt(unit * unit - x * x)
        norm = unit * unit + v * v + 2 * x * v
        slope = 2 * v * unit * unit // norm
        real = (unit * unit + v * v) * x // norm
        imag = (unit * unit - v * v) * y // norm
        rows.append([slope, -real, imag])
        if x:
            rows.append([slope, real, imag])
    num, den = product_at(k, unit, roots, v)
    return {"gain": num * unit // den, "rows": rows}


def create(k, eps):
    if type(k) is not int or not 2 <= k <= 64:
        raise ValueError("width must be an integer from 2 to 64")
    if type(eps) not in (int, F, str):
        raise ValueError("use an integer, Fraction or exact decimal string for the error")
    eps = error_input(eps) if type(eps) is str else F(eps)
    if not 0 <= eps <= 1 or eps.denominator.bit_length() > 1600:
        raise ValueError("invalid error or denominator too large")
    doc = {
        "scheme": "interval-linear-v1",
        "width": k,
        "error": [eps.numerator, eps.denominator],
    }
    if eps >= F(1, 2):
        doc["constant"] = [(1 - eps).numerator, (1 - eps).denominator]
    else:
        bits = 128 + 4 * k + eps.denominator.bit_length()
        unit = 1 << bits
        roots = cells(k, bits)
        left = scalar(k, eps, bits)
        right = min(left + 1, unit)
        lo, lo_d = product_at(k, unit, roots, left)
        hi, hi_d = product_at(k, unit, [r + 1 for r in roots], right)
        # The denominator varies in the same direction as the numerator.
        lower = (lo << 64) // hi_d
        upper = ((hi << 64) + lo_d - 1) // lo_d
        must(0 <= upper - lower <= 2, "cost enclosure too coarse")
        doc.update(bits=bits, cosine=list(roots), u=left, gain64=[lower, upper])
        if eps:
            doc["filter"] = rounded(k, eps, bits, roots)
    verify.check(doc, k, eps)
    return doc


def save(path, doc):
    verify.check(doc)
    path = Path(path)
    text = dumps(doc, sort_keys=True, indent=2, allow_nan=False) + "\n"
    with path.open("x", encoding="ascii", newline="\n") as out:
        out.write(text)
    readback = verify.read(path)
    if readback != doc:
        raise ValueError("saved record changed")
    return verify.check(readback, doc["width"], F(*doc["error"]))


def main():
    cli = ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument("output", type=Path, help="fresh output file")
    cli.add_argument("--width", required=True, type=int)
    cli.add_argument("--error", required=True)
    args = cli.parse_args()
    try:
        eps = error_input(args.error)
        doc = create(args.width, eps)
        result = save(args.output, doc)
        print("Wrote and verified", args.output)
        verify.show(result)
    except (ValueError, ArithmeticError, OSError, RecursionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
