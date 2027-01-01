"""Exact scalar checks for the entropy deficit paper. Requires Python 3.10+."""

import re
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without Python optimization so that assertions are active.")

TEX = Path(__file__).with_name("main.tex").read_text(encoding="utf-8")
SCALE = 10**48


def floor_scaled(x):
    return F(x.numerator * SCALE // x.denominator, SCALE)


@dataclass(frozen=True)
class Bounds:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    def __neg__(self):
        return Bounds(-self.hi, -self.lo)

    def __add__(self, other):
        other = interval(other)
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) - self

    def __mul__(self, other):
        other = interval(other)
        products = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Bounds(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0
        return Bounds(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * interval(other).reciprocal()

    def __rtruediv__(self, other):
        return interval(other) * self.reciprocal()

    def rounded(self):
        return Bounds(floor_scaled(self.lo), -floor_scaled(-self.hi))

    def verify(self, text, decimal_places):
        radius = F(1, 2 * 10**decimal_places)
        assert F(text) - radius < self.lo <= self.hi < F(text) + radius, text


def interval(x):
    if isinstance(x, Bounds):
        return x
    return Bounds(F(x), F(x))


def root(x):
    x = interval(x)
    lo = isqrt(x.lo.numerator * SCALE**2 // x.lo.denominator)
    hi = isqrt(x.hi.numerator * SCALE**2 // x.hi.denominator) + 1
    return Bounds(F(lo, SCALE), F(hi, SCALE))


def log_reduced(x):
    """For 1 <= x <= 2 use twice the series for atanh((x-1)/(x+1))."""
    assert F(1) <= x <= 2
    z = (x - 1) / (x + 1)
    total = F(0)
    term = z
    for j in range(100):
        total += 2 * term / (2 * j + 1)
        term *= z * z
        if term < F(1, 10**55):
            break
    remainder = 2 * term / ((2 * j + 3) * (1 - z * z))
    return Bounds(total, total + remainder).rounded()


LOG2 = log_reduced(F(2))


@lru_cache(None)
def log_exact(x):
    x = F(x)
    assert x > 0
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / F(2) ** exponent
    if y < 1:
        y *= 2
        exponent -= 1
    return log_reduced(y) + exponent * LOG2


def arctan_reciprocal(d):
    """Alternating partial sums bracket arctan(1/d)."""
    terms = [F((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(45)]
    return Bounds(sum(terms[:-1]), sum(terms)).rounded()


PI = 16 * arctan_reciprocal(5) - 4 * arctan_reciprocal(239)
Q = F(4873, 20000)
P = 2 * Q / 3
A = 1 - P
T = 1 - 2 * P
R = P / A
ELL = -log_exact(R)


def check_table():
    rows = re.findall(
        r"\$(0\.[0-9]+|4873/20000)\$\s*&\s*\$([0-9.]+)\$\s*&\s*"
        r"\$([0-9.]+)\$\s*&\s*\$([0-9.]+)\$",
        TEX,
    )
    assert [F(row[0]) for row in rows] == [F(23, 100), F(24, 100), Q]
    for q, before, general, restricted in rows:
        q = F(q)
        t = 1 - 4 * q / 3
        gamma = -log_exact(1 - t * t) / 2
        old = 1 / log_exact(F(3, 4) / q)
        old.verify(before, 4)
        (1 / gamma).verify(general, 4)
        (3 / gamma).verify(restricted, 4)
        assert old.hi < (1 / gamma).lo
        if q == Q:
            gamma.verify("0.304223836571", 12)
            (1 / gamma).verify("3.28705341196", 11)
            (3 / gamma).verify("9.86116023588", 11)
    clone = log_exact(F(9, 5)) / 2
    assert F("0.2938933") < clone.lo < clone.hi < F("0.2938934")
    assert 13**13 > 2**48
    assert F(9, 14) ** 2 < F(7, 16)
    print("Table 1 and the stated scalar coefficients passed.")


def check_weight_plot():
    rows = re.findall(
        r"(\d+)/([0-9.]+)/([0-9.]+)",
        TEX.split(r"\foreach \j/\a/\b in {")[1].split("}")[0],
    )
    assert len(rows) == 17
    total = F(0)
    for j, (index, measured, uniform) in enumerate(rows):
        assert j == int(index)
        actual = comb(16, j) * P**j * A ** (16 - j)
        fraction = F(comb(16, j), 2**16)
        interval(100 * actual).verify(measured, 5)
        interval(100 * fraction).verify(uniform, 5)
        if j == 8:
            interval(100 * actual).verify("0.1511", 4)
            interval(100 * fraction).verify("19.64", 2)
        total += actual
    assert total == 1
    print("Figure 1 checked all 17 Hamming weights for each distribution.")


def scaled_classical(n=None):
    """Enclose sqrt(n) exp(n gamma) C_n, or its even limit when n is None."""
    if n == 1:
        return (-A * log_exact(A) - P * log_exact(P)) / (2 * root(A * P))
    assert n is None or (n >= 2 and n % 2 == 0)

    def coefficient(u):
        if n is None:
            return root(2 / PI)
        return root(n) * F(comb(n, n // 2 + u), 2**n)

    total = coefficient(0) * LOG2
    stop = 22 if n is None else min(22, n // 2)
    for u in range(1, stop + 1):
        w = R**u
        pair = (w + 1 / w) * log_exact(1 + w * w) + 2 * u * ELL * w
        total += coefficient(u) * pair
    # log(1+w^2) <= w^2. The two tails together cost at most
    # sum_{u>=m} (2+2u ell) R^u before the binomial factor.
    if n is None or stop < n // 2:
        m = stop + 1
        tail = 2 * R**m * (1 / (1 - R) + ELL * (m / (1 - R) + R / (1 - R) ** 2))
        upper = 1 if n is None else root(n).hi
        total += Bounds(F(0), upper * tail.hi)
    return total


def scaled_correction(n):
    """Enclose the off-diagonal entropy correction on the same scale."""
    z = (T / A) ** n
    scale = root(n) * A**n
    if n == 1:
        scale /= 2 * root(A * P)
    else:
        scale /= (4 * A * P) ** (n // 2)
    if n <= 64:
        phi = ((1 + z) * log_exact(1 + z) + (1 - z) * log_exact(1 - z)) / 2
    else:
        # phi(z) = sum_{j>=1} z^(2j)/((2j-1)(2j)).
        phi = Bounds(z * z / 2, z * z / (2 * (1 - z * z)))
    return scale * phi


def check_convergence_plot():
    segments = TEX.split("plot coordinates{")[1:]
    assert len(segments) == 2
    series = [
        re.findall(r"\((\d+),([.0-9]+)\)", chunk.split("}")[0]) for chunk in segments
    ]
    assert [len(row) for row in series] == [11, 11]
    dots = re.findall(
        r"(\d+)/([.0-9]+)", TEX.split(r"\foreach \x/\y in {")[1].split("}")[0]
    )
    assert dots == series[1]
    for j in range(11):
        n = 2**j
        c = scaled_classical(n)
        f = c - scaled_correction(n)
        assert 0 < f.lo <= f.hi < c.hi
        for row, bounds in zip(series, [c, f]):
            index, printed = row[j]
            assert int(index) == j
            bounds.verify(printed, 6)
    limit = scaled_classical()
    assert F("1.5291654") < limit.lo <= limit.hi < F("1.5291655")
    limit.verify("1.529165", 6)
    print("Figure 2 checked both scaled entropies through n=1024 and the even limit.")


if __name__ == "__main__":
    check_table()
    check_weight_plot()
    check_convergence_plot()
    print("All rational enclosures passed.")
