"""Certify a candidate sequence of active indices for the full real-valued curve."""

from fractions import Fraction as Q
from functools import cache
from typing import NamedTuple

from profile_check import ETA, dot, matrix, norm1, require


def enclose(rows, rhs):
    """Solve A0 x0 = b and bound every coordinate error for |A-A0| <= ETA."""
    n = len(rhs)
    require(len(rows) == n and all(len(row) == n for row in rows), "system shape")
    a = [list(map(Q, row)) + [Q(i == j) for j in range(n)] for i, row in enumerate(rows)]
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        require(p is not None, "singular midpoint system")
        a[j], a[p] = a[p], a[j]
        pivot = a[j][j]
        a[j] = [v / pivot for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                factor = a[i][j]
                a[i] = [u - factor * v for u, v in zip(a[i], a[j], strict=True)]
    inv = [row[n:] for row in a]
    for j, col in enumerate(zip(*inv)):
        require(all(dot(row, col) == (i == j) for i, row in enumerate(rows)), "inverse")
    centre = [dot(row, rhs) for row in inv]
    rho = n * ETA * max(map(norm1, inv))
    require(rho < 1, "insufficient precision for inversion")
    return centre, rho * max(map(abs, centre)) / (1 - rho)


def product_error(row, x, error):
    """The row is known to ETA per entry and x to error per entry."""
    return ETA * norm1(x) + (norm1(row) + len(row) * ETA) * error


def signs(x, error):
    return all((-1) ** i * v > error for i, v in enumerate(x))


def vertex(f, r):
    # Unknowns alpha[1:r], common minimum, height.  Equalities at j=0,...,r.
    rows = [[1] * r + [0, 0]]
    for j in range(r + 1):
        rows.append(list(f[j][:r]) + [-1, -int(j % 2 == 0)])
    x, error = enclose(rows, [0, -1] + [0] * r)
    alpha = x[:r]
    base, height = x[r:]
    require(height > error and signs(alpha, error), "vertex signs")
    for row in f[r + 1 :]:
        y = dot(row[:r], alpha)
        dy = product_error(row[:r], alpha, error)
        require(base + error < y - dy, "vertex below minimum")
        require(y + dy < base + height - 2 * error, "vertex above maximum")
    return alpha, height, error


def support(f, r):
    # Unknowns q[0:r], centre, penalty. The even mass is one, total mass zero.
    rows = [[1] * r + [0, 0], [int(j % 2 == 0) for j in range(r)] + [0, 0]]
    cols = list(zip(*f[:r]))
    for i in range(r):
        rows.append(list(cols[i]) + [-1, (-1) ** i])
    x, error = enclose(rows, [0, 1] + [0] * r)
    q = x[:r]
    centre, penalty = x[r:]
    require(penalty > error and signs(q, error), "support signs")
    for col in cols[r:]:
        g = dot(col, q)
        dg = product_error(col, q, error)
        require(abs(g - centre) + dg + 2 * error < penalty, "inactive column")
    return q, penalty, error


class Segment(NamedTuple):
    t: Q  # Right endpoint
    dt: Q  # Absolute error in t
    height: Q  # Value at the right endpoint
    dh: Q
    penalty: Q  # Negative of the slope
    dp: Q
    alpha: tuple
    q: tuple


@cache
def segments(m):
    """Either certify all descending pieces and the start of the plateau or fail."""
    f = matrix(m)
    result = []
    left, dleft, value = Q(0), Q(0), Q(1)
    for r in range(2, m + 1):
        alpha, height, dh = vertex(f, r)
        q, penalty, dp = support(f, r)
        t, dt = norm1(alpha), r * dh
        require(left + dleft < t - dt, "endpoint order")
        if result:
            prev = result[-1]
            require(penalty + dp < prev.penalty - prev.dp, "slope order")
        # Check that both midpoint systems also give the same affine segment.
        require(q[0] - left * penalty == value, "left endpoint mismatch")
        require(q[0] - t * penalty == height, "right endpoint mismatch")
        result.append(
            Segment(
                t,
                dt,
                height,
                dh,
                penalty,
                dp,
                tuple(alpha + [Q(0)] * (m - r)),
                tuple(q + [Q(0)] * (m + 1 - r)),
            )
        )
        left, dleft, value = t, dt, height
    if result:
        require(abs(value - Q(1, m)) <= result[-1].dh, "plateau mismatch")
    return tuple(result)
