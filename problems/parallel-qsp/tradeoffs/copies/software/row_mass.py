"""Integer enclosures for a central strip of a binomial distribution.

The mode has unnormalised weight 1.  Bounds in the returned lists are
integers in units of 2**(-88).  No factorials, logs or floating point.
"""

from fractions import Fraction as Q

UNIT = 1 << 88


def require(test, where):
    if not test:
        raise ValueError(where)


def strip(n, a, b, radius=1900):
    """Weights on first..last, total lower, total upper, upper omitted."""
    require(all(type(v) is int for v in (n, a, b, radius)), "integer parameters required")
    require(0 < a < b and 0 < radius < n, "binomial parameters")
    mode = (n + 1) * a // b
    first = max(0, mode - radius)
    last = min(n, mode + radius)
    low = [UNIT] * (last - first + 1)
    high = low.copy()
    c = b - a
    for i in range(mode + 1, last + 1):
        u = (n - i + 1) * a
        v = i * c
        j = i - first
        low[j] = low[j - 1] * u // v
        high[j] = (high[j - 1] * u + v - 1) // v
    for i in range(mode - 1, first - 1, -1):
        u = (i + 1) * c
        v = (n - i) * a
        j = i - first
        low[j] = low[j + 1] * u // v
        high[j] = (high[j + 1] * u + v - 1) // v
    missing = first * high[0] + (n - last) * high[-1]
    return first, low, high, sum(low), sum(high) + missing, missing


C = Q(16**64, 15**60)


def f(x):
    return C * x**124 * (1 - x * x) ** 4


def target(x):
    return f(x) + f(1 - x)
