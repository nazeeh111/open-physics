"""Certified positive-sign Fourier transform at dyadic orders.

Each input integer a represents a / U. Each real output is enclosed by
(value +/- error) / U. No twiddle file, numerical FFT, or libm is trusted.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

from verify import integer, require

U = 1 << 128


def atan(d):
    s = sum(Q((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(56))
    return s, s + Q(1, 113 * d**113)


def unit(n):
    a, b = atan(5)
    c, d = atan(239)
    lo = 2 * (16 * a - 4 * d) / n
    hi = 2 * (16 * b - 4 * c) / n
    t = lo * U // 1
    require(0 < t and U * hi <= t + 2 and hi < Q(1, 4), "angle series")
    # Alternating sine and cosine series through orders 41 and 40.
    require(U < 4**42 * factorial(42), "Taylor tail")

    def series(start):
        return sum(
            ((-1) ** j * t ** (2 * j + start) * U)
            // (U ** (2 * j + start) * factorial(2 * j + start))
            for j in range(21)
        )

    return series(0), series(1)


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d) // U, (b * c + a * d) // U


@lru_cache(maxsize=1)
def circle(n):
    require(32 <= integer(n) <= 1 << 20 and n & (n - 1) == 0, "dyadic order")
    root = unit(n)
    t = [(U, 0)]
    for _ in range(n // 2 - 1):
        t.append(mul(t[-1], root))
    return t


def transform(a):
    """Real part only. One uniform absolute error integer for the entire row."""
    n = len(a)
    roots = circle(n)
    require(all(abs(integer(x)) <= 4 * U for x in a), "transform input magnitude")
    p = [(x, 0) for x in a]
    rev = 0
    for j in range(1, n):
        k = n >> 1
        while k & rev:
            rev ^= k
            k >>= 1
        rev ^= k
        if j < rev:
            p[j], p[rev] = p[rev], p[j]
    m = 1
    while m < n:
        step = n // (2 * m)
        for i in range(0, n, 2 * m):
            for j in range(m):
                c, d = p[i + j]
                e, f = mul(p[i + j + m], roots[j * step])
                p[i + j] = (c + e, d + f)
                p[i + j + m] = (c - e, d - f)
        m *= 2
    # The root has complex error below 64/U and multiplication below 2/U.
    # All powers are within 256n/U. For blocks of length r the exact entries
    # have modulus at most 4r. Each stage adds at most 2048 n/U to the
    # normalized (divided by block length) error, including propagated error.
    return [u[0] for u in p], 2048 * n * n * (n.bit_length() - 1)


def abscissae(n):
    t = circle(n)
    for a, _ in t[: n // 4]:
        lo = a - 256 * n
        hi = min(U, a + 256 * n)
        require(0 < lo <= hi, "nonpositive cosine")
        yield lo, hi
