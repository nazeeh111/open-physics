"""Small rational enclosures for the finite examples. Uses the standard library."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path

FILES = Path(__file__).resolve().parent.parent
TEX = FILES.parent if FILES.name == "anc" else FILES


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def ceildiv(a, b):
    return -((-a) // b)


def series(z):
    """Enclose 2 atanh(z) in units of 2^-128 when 0 <= z <= 1/3."""
    check(0 <= z <= F(1, 3), "atanh argument outside the certified range")
    scale = 2**128
    a, b = z.numerator, z.denominator
    lo, hi = (a * scale) // b, ceildiv(a * scale, b)
    d, e = (a * a * scale) // (b * b), ceildiv(a * a * scale, b * b)
    left = right = 0
    for odd in range(1, 96, 2):
        left += (2 * lo) // odd
        right += ceildiv(2 * hi, odd)
        lo, hi = (lo * d) // scale, ceildiv(hi * e, scale)
    # The tail starts at z^97. Twice the geometric factor is at most 9/4.
    right += ceildiv(3 * hi, 97)
    return F(left, scale), F(right, scale)


LOG2 = series(F(1, 3))


@lru_cache(maxsize=4096)
def log_bounds(q):
    q = F(q)
    check(q > 0, "nonpositive logarithm argument")
    exponent = q.numerator.bit_length() - q.denominator.bit_length()
    r = q / (F(2) ** exponent)
    if r < 1:
        r *= 2
        exponent -= 1
    check(1 <= r < 2, "range reduction")
    lo, hi = series((r - 1) / (r + 1))
    delta = [exponent * a for a in LOG2]
    return lo + min(delta), hi + max(delta)


class Box:
    """Closed rational interval."""

    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        check(self.lo <= self.hi, "reversed bounds")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __abs__(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Box(0, max(self.hi, -self.lo))

    def __add__(self, b):
        b = box(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = box(b)
        values = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(values), max(values))

    __rmul__ = __mul__

    def inverse(self):
        check(self.lo * self.hi > 0, "division by a box containing zero")
        return Box(1 / self.hi, 1 / self.lo)

    def __truediv__(self, b):
        return self * box(b).inverse()

    def __rtruediv__(self, b):
        return self.inverse() * b

    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        if self.lo == self.hi == 0:
            return 0
        raise ArithmeticError("undecided sign")

    def rounded(self, places=6):
        scale = 10**places
        low, high = (int((x * scale + F(1, 2)) // 1) for x in (self.lo, self.hi))
        check(low == high, "undecided rounding")
        a, b = divmod(abs(low), scale)
        return ("-" if low < 0 else "") + f"{a}.{b:0{places}d}"


def box(x):
    return x if isinstance(x, Box) else Box(x)


def log(x):
    x = box(x)
    return Box(log_bounds(x.lo)[0], log_bounds(x.hi)[1])


def bracket(func, left, right, steps=76):
    """Narrow an opposite-sign bracket. Uniqueness, where needed, is analytic."""
    a, b = F(left), F(right)
    low = box(func(a)).sign()
    check(a < b and low * box(func(b)).sign() == -1, "bad initial bracket")
    for _ in range(steps):
        mid = (a + b) / 2
        sign = box(func(mid)).sign()
        if sign == 0:
            return Box(mid)
        if sign == low:
            a = mid
        else:
            b = mid
    return Box(a, b)


def records(title, name, data, tables):
    parser = ArgumentParser(description=title)
    parser.add_argument("--write", action="store_true", help="regenerate the files")
    write = parser.parse_args().write
    files = {FILES / "cases" / name: json.dumps(data, indent=2) + "\n"}
    files.update({TEX / key: value.rstrip() + "\n" for key, value in tables.items()})
    for file, text in files.items():
        if write:
            file.write_text(text, encoding="utf-8")
        check(file.read_bytes() == text.encode(), f"record mismatch in {file.name}")
