"""Cover the full two-coordinate support with meridian bounds."""

from functools import lru_cache
from math import isqrt

from algebra import PI, F, U, ceil, floor, need

from small import GOAL, RMIN

N = 2048
M = 384
A = 240
SZ = 1 << 44


def pair(k, q):
    # sin and cos of k*pi/(2*q), with absolute errors below 2^-62
    # Using the rounded 2^96 grid in the Taylor recurrence.
    t = 1 << 96
    a = floor(PI * t * k / (2 * q))
    s = u = a
    c = v = t
    for n in range(2, 39, 2):
        u = (-u * a * a) // (t * t * n * (n + 1))
        v = (-v * a * a) // (t * t * n * (n - 1))
        s += u
        c += v
    return s, c


@lru_cache(None)
def roof(s):
    # Support inequalities R + j/A Y <= b/SZ. Optimize first on a height mesh,
    # then integrate at longitude midpoints. Both steps charge curvature.
    t = 1 << 96
    u = []
    v = []
    for i in range(N + 1):
        z, c = pair(i, N)
        f = floor(PI * t * i / (2 * N))
        for l in range(1, (s + 1) // 2 + 1):
            f = ((2 * l - 1) * f + z * c ** (2 * l - 1) // t ** (2 * l - 1)) // (2 * l)
        u.append(ceil(F(SZ * (t * t - z * z), 2 * t * t)) + 1)
        v.append(ceil(F(SZ * f, t)) + 1)
    lon = [ceil(F(SZ * pair(2 * i + 1, 2 * M)[1], t)) + 1 for i in range(M)]
    prices = [SZ // 2]
    ind = [0] * M
    scale = A * SZ
    for j in range(1, 4 * A + 1):
        total = 0
        for i, x in enumerate(lon):
            k = ind[i]
            a = j * x
            while k < N and scale * (u[k + 1] - u[k]) + a * (v[k + 1] - v[k]) > 0:
                k += 1
            ind[i] = k
            # certify the maximization despite roundoff. The derivative of
            # the exact objective is decreasing in z. A neighbor lower by
            # more than the rounding allowance locates the top.
            value = scale * u[k] + a * v[k]
            tol = 4 * scale + 4 * a
            for sign in (-1, 1):
                h = k + sign
                while 0 <= h <= N:
                    sample = scale * u[h] + a * v[h]
                    if sample < value - tol:
                        break
                    need(sample <= value)
                    h += sign
            total += value
        b = F(j, A)
        pay = (PI + F(1, 10**29)) ** 2 * (
            (1 + s * b) / (32 * N * N) + (b * b + b) / (96 * M * M)
        )
        prices.append(-(-total // (scale * M)) + ceil(pay * SZ))
    return prices


# Ellipses in integer-normalized coordinates. Complete squares without division.
TGT = 10**12
YM = 10**7
RBASE = ceil(RMIN * TGT)


def ellipse(t, R, Y, V, pen):
    # Coefficients are enclosed by replacing each rounded centre and constant
    # by a fixed adverse error, using the explicit bounds on input prices.
    a, b, g, u = [t[k] for k in ("g0", "beta", "g", "gamma")]
    need(0 < a < 4 * U and 0 < g < 4 * U and abs(b) < 2 * U and abs(u) < 2 * U)
    need(-1 < R < 1 and -1 < Y < 1)
    p = floor(R * TGT)
    q = floor(Y * TGT)
    c = floor((GOAL - V - pen - F(1, 10**10)) * U * TGT * TGT)
    return a, b * TGT, 2 * g, 2 * u * TGT, p, q, c


def horiz(row, y):
    a, b, g, u, p, q, c = row
    j = y * (TGT // YM) - q
    d = b * b + 4 * a * (c - j * (g * j + u))
    if d <= 0:
        return 1, 0
    w = isqrt(d - 1)
    return p - ((b + w) // (2 * a)), p + (w - b) // (2 * a)


def chain(intervals, low, high):
    # At y0 and y1 the same ellipses must overlap.
    used = []
    for i, (x, xp) in enumerate(zip(*intervals)):
        if x[0] <= x[1] and xp[0] <= xp[1] and x[0] <= low and xp[0] <= low:
            used.append(i)
    if not used:
        return False, []
    marked = set(used)
    for i in used:
        a = intervals[0][i]
        b = intervals[1][i]
        if a[1] >= high[0] and b[1] >= high[1]:
            return True, used[:]
        for k, (m, n) in enumerate(zip(*intervals)):
            if k in marked:
                continue
            if max(a[0], m[0]) <= min(a[1], m[1]) and max(b[0], n[0]) <= min(
                b[1], n[1]
            ):
                marked.add(k)
                used.append(k)
    return False, used


def cover(s, ell):
    prices = roof(s)

    @lru_cache(None)
    def intervals(y):
        return [horiz(q, y) for q in ell]

    todo = [(0, YM)]
    count = 0
    while todo:
        lo, hi = todo.pop()
        mid = lo + hi
        # A small subset of the mesh suffices for repeated searches.
        left, right = 0, len(prices) - 1
        while left < right:
            j = (left + right) // 2
            if (prices[j + 1] - prices[j]) * A * (2 * YM) < mid * SZ:
                left = j + 1
            else:
                right = j
        j = left
        top = [
            -(-(prices[j] * A * YM - j * w * SZ) * TGT // (SZ * A * YM))
            for w in (lo, hi)
        ]
        if top[0] < RBASE:
            continue
        ends = [intervals(lo), intervals(hi)]
        yes, _ = chain(ends, RBASE, top)
        if yes:
            count += 1
        elif hi - lo <= 1:
            raise ValueError(("Failed to cover a strip", s, lo, hi))
        else:
            todo.extend([(mid // 2, hi), (lo, mid // 2)])
    return count
