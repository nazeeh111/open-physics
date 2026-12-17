"""Exact curvature and measurement tests for the two-event inequality."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise
from math import comb, factorial, lcm


def test(ok, msg):
    if not ok:
        raise ValueError(msg)


def variables(r, h, sgn):
    m = 1 + 8 * h * h
    v = sgn * r * (1 - 8 * h * h) / m
    w = sgn * r * 2 * h / m
    u = (-v + 8 * w) / 3
    wp = (v + w) / 3
    m = m**4

    def order(v, w, u, wp):
        p, t = (1 + v) / 2, (1 + u) / 2
        q = 1 - p
        delta = 2 * (F(1, 3) + 4 * r * r / 45)
        e = delta * w * w
        f = delta * wp * wp
        d = delta * wp * w
        c = (p + t) / 2 - F(1, 3) + d
        P = (p - e) * f + c * c
        Q = (q - e) * f + (t - c) ** 2
        R = (p * q - e) * f + p * (t - c) ** 2 + q * c * c - e * t * t
        return tuple(m * x for x in (p * q * f, p * Q, q * P, R))

    return order(v, w, u, wp) + order(u, wp, v, w)


@lru_cache(None)
def samples(n):
    # At 0,1/n,...,1, the Bernstein evaluation matrix times n^n
    # and exact inverse with a common positive multiplier
    mat = [
        [F(comb(n, j) * i**j * (n - i) ** (n - j)) for j in range(n + 1)]
        + [F(i == j) for j in range(n + 1)]
        for i in range(n + 1)
    ]
    for i in range(n + 1):
        s = mat[i][i]
        mat[i] = [a / s for a in mat[i]]
        for j in range(n + 1):
            if i != j:
                mat[j] = [a - mat[j][i] * b for a, b in zip(mat[j], mat[i])]
    rows = [row[n + 1 :] for row in mat]
    scale = lcm(*(x.denominator for row in rows for x in row))
    return tuple(tuple(int(scale * x) for x in row) for row in rows)


def convert(points):
    return tuple(
        tuple(sum(a * b for a, b in zip(col, row)) for col in zip(*points))
        for row in samples(len(points) - 1)
    )


def patch(sgn, h0, h1):
    values = [
        [variables(F(i, 6), h0 + (h1 - h0) * F(j, 8), sgn) for j in range(9)]
        for i in range(7)
    ]
    d = lcm(*(s.denominator for row in values for p in row for s in p))
    v = [convert([tuple(int(d * x) for x in p) for p in row]) for row in values]
    return tuple(zip(*(convert(row) for row in zip(*v))))


def split_line(line):
    a = []
    b = []
    for n in range(len(line) - 1, -1, -1):
        a.append(tuple(i << n for i in line[0]))
        b.append(tuple(i << n for i in line[-1]))
        line = [tuple(x + y for x, y in zip(left, r)) for left, r in pairwise(line)]
    return a, b[::-1]


def split2d(points, direction):
    if direction == 0:
        return tuple(
            tuple(zip(*side))
            for side in zip(*(split_line(line) for line in zip(*points)))
        )
    return tuple(tuple(side) for side in zip(*(split_line(line) for line in points)))


def integer_row(row):
    g = lcm(*(x.denominator for x in row))
    return tuple(int(x * g) for x in row)


def constraints(mu, la, b0, b1, c, d):
    # Polarized quadratic Bernstein coefficients and the test on the other side
    a = []
    for i, j in ((b0, b0), (b0, b1), (b1, b1)):
        r = (i + j) / 2
        a.append(integer_row((mu + la * r, mu * r + la * i * j, -r, -i * j)))
    a.append(integer_row((1, d, -c, -c * d)))
    return tuple(a)


def check_row(p, goal):
    a, b, c, d = goal
    return all(a * x + b * y + c * z + d * t >= 0 for x, y, z, t in p)


def splitcheck(patch, tests, depth=0, tag=""):
    p = tuple((x, y, z, t) for row in patch for x, y, z, t, *_ in row)
    q = tuple((x, y, z, t) for row in patch for *_, x, y, z, t in row)
    left = [
        (i, h)
        for i, h in tests
        if not check_row(q, h[-1]) and not all(check_row(p, f) for f in h[:3])
    ]
    if not left:
        return 1
    if depth > 24:
        raise ValueError(("geometry", tag, len(left), [i for i, h in left[:8]]))
    return sum(
        splitcheck(P, left, depth + 1, tag + str(k))
        for k, P in enumerate(split2d(patch, depth % 2))
    )


def geometry(rows):
    cuts = [F(-1, 2), F(-1, 4), F(0), F(1, 2)]
    total = 0
    for sgn in (1, -1):
        for h0, h1 in pairwise(cuts):
            tag = str((sgn, h0, h1))
            n = splitcheck(patch(sgn, h0, h1), rows, tag=tag)
            print(tag, n, flush=True)
            total += n
    return total


@lru_cache(None)
def dj(n):
    return F(1, 2 * n + 1) - sum(dj(j) * F(1, 2 * (n - j) + 1) for j in range(1, n))


def floor_to(x, k=10**7):
    return F(x * k // 1, k)


def ceil_to(x, k=10**7):
    return -floor_to(-x, k)


@lru_cache(None)
def lower(s):
    return floor_to(sum(dj(i + 1) * s**i for i in range(7)), 10**12)


@lru_cache(None)
def floors(x0, x1):
    X = x0 * x0
    d = lower(X)
    dd = sum(i * dj(i + 1) * X ** (i - 1) for i in range(1, 7))
    w = 1 - x1 * x1
    mu = d * d / (1 - 2 * d)
    la = w * (1 + mu) + w * w * dd * 2 * (1 - d) / (1 - 2 * d) ** 2
    D = sum(X**i / (2 * i + 1) for i in range(1, 8))
    slope = sum(i * (2 * i - 1) * X ** (i - 1) / (2 * i + 1) for i in range(1, 9))
    return floor_to(mu), floor_to(la), floor_to(D), floor_to(slope)


def limit_z(x0, b):
    # bound Z by solving B<=b at X lower edge
    w = 1 - x0 * x0
    z1 = w * w * b / ((1 + w * b) * lower(x0 * x0))
    hi = ceil_to(z1, 10**4)
    lo = F(0)
    for rep in range(13):
        t = (hi + lo) / 2
        if t * lower(x0 * x0 + t) * (1 + w * b) > w * w * b:
            hi = t
        else:
            lo = t
    return ceil_to(hi, 10**5)


@lru_cache(None)
def upper(d):
    test(0 <= d < 1, "upper input")
    N = 35
    a = sum(d**i / (2 * i + 1) for i in range(N))
    e = sum(i * d ** (i - 1) / (2 * i + 1) for i in range(1, N))
    return (
        ceil_to(a + d**N / ((2 * N + 1) * (1 - d)), 10**12),
        ceil_to(e + d ** (N - 1) / (2 * (1 - d)), 10**12),
    )


@lru_cache(None)
def hl(d):
    return floor_to(sum(d**i / (2 * i + 1) for i in range(26)), 10**12)


def piece(x0, x1, b0, b1):
    mu, la, d, slope = floors(x0, x1)
    c = F(107, 500)
    if x0 < F(3, 10):
        z = limit_z(x0, b1)
        X = x1 * x1
        h1, j = upper(X + z)
        k = (h1 - hl(X)) / z
        c = min(c, ceil_to(2 * x1 * (1 - x1) * k + 4 * X * j * j / slope - d))
    return (mu, la, b0, b1, c, d)


def partition(n=200, r=20):
    xx = [F(i, n) for i in range(35 * n // 100)] + [
        F(35, 100),
        F(37, 100),
        F(40, 100),
        F(43, 100),
        F(47, 100),
        F(50, 100),
        F(55, 100),
        F(59, 100),
        F(63, 100),
    ]
    bb = [F(i, 6 * r) for i in range(r + 1)]
    rows = []
    for x0, x1 in pairwise(xx):
        for b0, b1 in pairwise(bb):
            mu, la, _, _, c, d = piece(x0, x1, b0, b1)
            rows.append(((x0, b0), constraints(mu, la, b0, b1, c, d)))
    return rows


@lru_cache(None)
def envelope(t):
    # eta(t)=sum_{i>=0} t^i/(2i+3), eta'(t)
    # Horner with exact downward and upward rounding
    n = 96
    a = b = f = g = F(0)
    for j in reversed(range(n)):
        c, d = F(1, 2 * j + 3), F(j + 1, 2 * j + 5)
        a = floor_to(t * a + c, 10**10)
        b = ceil_to(t * b + c, 10**10)
        f = floor_to(t * f + d, 10**10)
        g = ceil_to(t * g + d, 10**10)
    rem = ceil_to(t**n / (1 - t), 10**10)
    return a, b + rem, f, g + rem


def bound_curv(i, j, d=0):
    n = 2**d
    l, h = F(i, n), min(F(i + 1, n), F(7, 8))
    v0, v1 = F(j, n), min(F(j + 1, n), h)
    if l >= h or v0 > h:
        return 0
    e0, _, f0, _ = envelope(l)
    _, e1, _, f1 = envelope(h)
    q0 = max(0, h + 1 / e1 - 2)
    q1 = l + 1 / e0 - 2
    if q1 <= 0:
        return 1
    w0, w1 = 1 - h + v0, min(1, 1 - l + v1)
    # The maximum of a concave quadratic in V with 1-s replaced by 1-h.
    c = F(107, 500)
    k = 1 - h
    vertex = (q1 * (1 - c * k) - 2 * c * k) / (2 * c * (q1 + 1))
    t = min(v1, max(v0, vertex))
    good = q1 * t * (1 - c * (k + t)) < c * (k + t) ** 2
    H0, H1 = 1 + l * e0, 1 + h * e1
    if good and v0 * H0**2 <= F(53, 100):
        J0, J1 = 2 * (e0 + l * f0), 2 * (e1 + h * f1)
        g0, g1 = H0 - 1 / (1 - v1), H1 - 1 / (1 - v0)
        a0, a1 = 1 - f1 / e0**2, 1 - f0 / e1**2
        r = max(a0 * g0, a0 * g1, a1 * g0, a1 * g1) - q0 * J0
        u = max(0, g1 + J1 * v1)
        good = max(r * w0 * w0, r * w1 * w1) + (2 * w1 + q1 * v1) * q1 * u <= 0
    if good:
        return 1
    test(d < 17, ("curvature", l, h, v0, v1))
    return sum(bound_curv(2 * i + x, 2 * j + y, d + 1) for x in (0, 1) for y in (0, 1))


def curvature():
    s = F(7, 8)
    test(s + 1 / envelope(s)[0] < 2, "curvature cutoff")
    test(hl(F(63, 100) ** 2) > F(7, 6), "one-axis cutoff")
    # 6 h cosh h - 7 sinh h>0 at h^2=53/100
    test(
        sum((12 * j - 1) * F(53, 100) ** j / factorial(2 * j + 1) for j in range(4))
        > 0,
        "hyperbolic cutoff",
    )
    print("Scalar curvature boxes", bound_curv(0, 0), flush=True)


if __name__ == "__main__":
    curvature()
    rows = partition()
    test(len(rows) == 1560, "cell count")
    print("Paired inequalities for", len(rows), "cells")
    print("Angle rectangles", geometry(rows))
    print("Two-event inequalities verified.")
