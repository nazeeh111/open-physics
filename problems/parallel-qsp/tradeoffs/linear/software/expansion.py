"""Rigorous finite checks of the parity expansion from the cost records.

A Machin bracket for pi, a geometric expansion for Catalan's constant,
alternating Taylor bounds and atanh bounds keep every decision rational.
These examples are separate from the general proof.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path

import verify

HERE = Path(__file__).resolve().parent.parent
N = 56


def arcs(u, power):
    """Enclose sum (-1)^j u^(2j+1)/(2j+1)^power for small u."""
    verify.require(0 < u <= F(1, 3), "alternating range")
    lo = sum((-1) ** j * u ** (2 * j + 1) / (2 * j + 1) ** power for j in range(N))
    return lo, lo + u ** (2 * N + 1) / (2 * N + 1) ** power


def pi_interval():
    a, b = arcs(F(1, 5), 1)
    c, d = arcs(F(1, 239), 1)
    return 16 * a - 4 * d, 16 * b - 4 * c


@lru_cache(maxsize=1)
def catalan():
    # Expand (1+x^2)^(-1) as half the geometric series in (1-x^2)/2,
    # integrate against -log x on [0,1], and bound the remaining tail.
    total = F(0)
    for m in range(N):
        term = sum(F((-1) ** j * comb(m, j), (2 * j + 1) ** 2) for j in range(m + 1))
        verify.require(0 < term <= 1, "Catalan integral")
        total += term / 2 ** (m + 1)
    return total, total + F(1, 2**N)


def atanh_log(x):
    verify.require(1 <= x <= 2, "log range")
    t = (x - 1) / (x + 1)
    lo = sum(2 * t ** (2 * j + 1) / (2 * j + 1) for j in range(30))
    return lo, lo + 2 * t**61 / (61 * (1 - t * t))


def log_interval(x):
    verify.require(x >= 1, "positive log")
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**exponent:
        exponent -= 1
    unit = 1 << 80
    a = x.numerator * unit
    b = x.denominator * (2**exponent)
    lo, hi = F(a // b, unit), F(-((-a) // b), unit)
    l2, h2 = atanh_log(F(2))
    return exponent * l2 + atanh_log(lo)[0], exponent * h2 + atanh_log(hi)[1]


def check_case(k, name, u):
    record = verify.read(HERE / "cases" / f"k{k:02}-{name}.json")
    delta = F(1, 2) - u ** (2 * k) / (1 + u ** (4 * k))
    low, high = verify.check(record, k, delta)["cost2"]
    unit = 1 << record["bits"]
    A0 = F(2 * sum(record["cosine"]), unit)
    A1 = A0 + F(2 * (k // 2), unit)
    quotient = 2 * (1 + u ** (4 * k))
    a = log_interval(quotient * low)[0] / 2
    b = log_interval(quotient * high)[1] / 2
    j0, j1 = catalan() if u == 1 else arcs(u, 2)
    p0, p1 = pi_interval()
    sech = 2 * u / (1 + u * u)
    # J is twice the inverse tangent series with squared denominators.
    w0 = (a - 4 * k * j1 / p0) / sech
    w1 = (b - 4 * k * j0 / p1) / sech
    sigma = (-1) ** k
    d0, d1 = sorted((sigma * w0, sigma * w1))
    ell0 = p0 * abs(3 * sigma - 1) / (24 * k)
    ell1 = p1 * abs(3 * sigma - 1) / (24 * k)
    lim0, lim1 = sorted((sigma * (A0 - 2 * k / p0), sigma * (A1 - 2 * k / p1)))
    err = max(abs(d0 - ell1), abs(d1 - ell0))
    verify.require(0 < d0 <= d1 < lim0 <= lim1, "sign and limit")
    verify.require(err < lim0 - ell1, "sharp remainder")
    verify.require(
        lim1 - ell0 < p0**3 / (360 * (1 - F(1, 2 * k)) ** 3 * k**3), "uniform remainder"
    )
    if u == 1:
        verify.require(d1 < ell0, "initial sign")
    else:
        verify.require(d0 > ell1, "near-threshold sign")
    return d0, d1


if __name__ == "__main__":
    count = 0
    for k in (3, 4, 5, 8, 16, 32):
        before = check_case(k, "exact", F(1))
        after = check_case(k, "scale", F(1, k))
        verify.require(before[1] < after[0], "ordered normalized corrections")
        count += 2
    print(count, "parity and sharp remainder intervals checked using rational arithmetic.")
