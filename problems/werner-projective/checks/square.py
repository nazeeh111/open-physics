"""Legendre multipliers of the rational squared filter, with integer bounds."""

from math import isqrt
from functools import lru_cache

R = 1 << 108


def coeffs(K):
    d = (K + 1) ** 2
    x = (j * (j + 1) for j in range(K + 1))
    return [
        R * (d - u) * (200 * d * d - 89 * d * u + 14 * u * u) // (200 * d * d * d)
        for u in x
    ]


def step(i, p, q):
    # p,q are coefficients of P_(i-2) B and P_(i-1) B.
    # Supply two extra zeros for each recurrence at the upper end.
    a = 2 * i - 1
    q = q + [0, 0]
    p = p + [0, 0]
    row = [(a * q[1] - 3 * (i - 1) * p[0]) // (3 * i)]
    for j in range(1, len(q) - 1):
        d1 = 2 * j - 1
        d2 = 2 * j + 3
        row.append(
            (
                a * (j * d2 * q[j - 1] + (j + 1) * d1 * q[j + 1])
                - (i - 1) * p[j] * d1 * d2
            )
            // (i * d1 * d2)
        )
    return row


@lru_cache(None)
def multipliers(K):
    # Each triple (lo,hi,d) encloses one odd multiplier in [lo/d,hi/d].
    h = coeffs(K)
    p = [0] * K
    q = [(2 * j + 1) * v for j, v in enumerate(h)]
    d = sum(u * v for u, v in zip(h, q))
    m = isqrt(d) + 1
    out = []
    for i in range(1, 2 * K):
        p, q = q, step(i, p, q)
        if i % 2:
            dot = sum(x * y for x, y in zip(h, q))
            err = m * i * (i + 1) * (K + i + 1) // 2
            out.append((dot - err, dot + err, d))
    return out
