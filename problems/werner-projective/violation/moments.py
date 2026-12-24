"""Directed integer integrals for the two Gram matrices and the angular prices."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

from geometry import S, charge, columns, integer, require, val

BITS = 640
Q = 1 << BITS
A = 10**48
D = 10**36


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def small(x, unit, n, alt):
    """First n odd terms, rounded by iterating multiplication by exact x."""
    a, b = x.numerator, x.denominator
    require(0 <= 2 * a <= b and unit <= 2 ** (2 * n), "series length")
    h = unit
    v = 0
    for k in range(1, 2 * n):
        h = h * a // b
        if k & 1:
            v += (-1 if alt and k % 4 == 3 else 1) * (h // k)
    return v


@lru_cache(None)
def pi4(unit, n):
    return 4 * small(F(1, 5), unit, n, True) - small(F(1, 239), unit, n, True)


@lru_cache(maxsize=32768)
def atan(t, unit=Q, n=328):
    require(0 <= t <= 1, "angle")
    if t <= F(1, 2):
        return small(t, unit, n, True)
    return pi4(unit, n) - small((1 - t) / (1 + t), unit, n, True)


@lru_cache(None)
def ln(x):
    require(x > 0, "positive log input")
    y = x
    k = 0
    while y >= 2:
        y /= 2
        k += 1
    while y < 1:
        y *= 2
        k -= 1
    require(-16 <= k <= 16, "log scaling")
    return 2 * (
        small((y - 1) / (y + 1), Q, 328, False) + k * small(F(1, 3), Q, 328, False)
    )


@lru_cache(None)
def moments(lo, hi, N):
    """Integrals of t^(k-1) (1-t^2) / (1+t^2)^27, k=0..N."""
    require(N <= 128, "moment limit")

    @lru_cache(None)
    def integ(k, p):
        if p <= 0:
            if p == 0:
                return floor(Q * (hi ** (k + 1) - lo ** (k + 1)) / (k + 1))
            return integ(k, p + 1) + integ(k + 2, p + 1)
        if k >= 2:
            return integ(k - 2, p - 1) - integ(k - 2, p)
        # primitive at the endpoints, using the standard reduction at k=0
        u = 1 + lo * lo
        v = 1 + hi * hi
        if k == 0:
            if p == 1:
                return atan(hi) - atan(lo)
            return floor(
                (
                    Q * (hi / v ** (p - 1) - lo / u ** (p - 1))
                    + (2 * p - 3) * integ(0, p - 1)
                )
                / (2 * p - 2)
            )
        if k == 1:
            if p == 1:
                return (ln(v) - ln(u)) // 2
            return floor(Q * (u ** (1 - p) - v ** (1 - p)) / (2 * p - 2))
        require(lo > 0 and k == -1, "negative index")
        return (
            ln(hi)
            - ln(lo)
            - integ(1, 1)
            + sum(floor(Q * (1 / v**j - 1 / u**j) / (2 * j)) for j in range(1, p))
        )

    return [integ(k - 1, 27) - integ(k + 1, 27) if k or lo else 0 for k in range(N + 1)]


def gram(law, chart):
    n = chart.n
    tax = F(law["tax"], S)
    prices = [F(j, S) for j in law["price"]]
    stream = charge(
        chart, prices, tax, F(law["whole"], S), F(law["edge"], S), law["velocity"]
    )
    L = n - 1 + 12
    G = [[[0] * L for _ in range(L)] for _ in range(2)]
    vzero = []
    for idx, ((lo, hi), (v, dv)) in enumerate(zip(chart.ends, stream, strict=True)):
        for m in (0, 1):
            funcs, base = columns(chart, idx, v, dv, m)
            if idx == 0:
                vzero.append(base)
            coeff = [integer(p) for p in funcs]
            N = max(len(p) - 1 for p, d in coeff)
            M = moments(lo, hi, 2 * N)
            # At the first panel all products have zero constant term.
            if idx == 0:
                require(all(p[0] == 0 for p, d in coeff), "origin")
            bounds = [F(sum(map(abs, p)), d) for p, d in coeff]
            require(
                max(bounds) ** 2 * 2**116 * D < tax * Q,
                "precision in integrated Gram matrix",
            )
            U = G[m]
            for i, (x, a) in enumerate(coeff):
                nz = [(k, u) for k, u in enumerate(x) if u]
                if not nz:
                    continue
                tmp = [sum(u * M[k + r] for k, u in nz) for r in range(N + 1)]
                for j in range(i + 1):
                    y, b = coeff[j]
                    num = sum(t * u for t, u in zip(tmp, y) if u)
                    q = (D * num * tax.denominator) // (Q * a * b * tax.numerator)
                    U[i][j] += q
                    if i != j:
                        U[j][i] += q
    for H in G:
        for i in range(L):
            H[i][i] += 2 * L * len(chart.p)
    return G, vzero


def trigs(P):
    """Return cos(2 pi j/P) and sinc(pi j/P)^2 at scale A."""
    pi = 4 * pi4(A, 87)
    require(A * 7**130 < factorial(130), "Taylor order")
    cos = []
    power = []
    for j in range(P):
        t = (2 * j * pi) // P
        v = sum(
            (-1) ** k * ((A * t ** (2 * k)) // (A ** (2 * k) * factorial(2 * k)))
            for k in range(65)
        )
        cos.append(v)
        if j:
            require(t > A // 25, "angle away from zero")
            power.append((2 * (A - v) * A**2) // (t * t))
        else:
            power.append(A)
    return cos, power


@lru_cache(maxsize=60000)
def endpoint(t):
    z = 2 * t / (1 + t * t)
    r = (1 - t * t) / (1 + t * t)
    return z, z * z / 2, z * r / 2 + F(atan(t, A, 87), A)


def integral(p, l, h):
    # p(t)/(1+t^2) with respect to dz
    a, b, c = p
    z = endpoint(l)
    v = endpoint(h)
    y = (a + c) * (v[0] - z[0]) + b * (v[1] - z[1]) + (a - c) * (v[2] - z[2])
    price = F(4000, A) * abs(a - c)
    return y / 2 - price, y / 2 + price


def roots(p):
    v, _ = integer(p)
    a, b, c = v
    if c < 0:
        a, b, c = -a, -b, -c
    if not c:
        if b:
            yield F(-a, b), F(-a, b)
    else:
        h = b * b - 4 * a * c
        if h < 0:
            return
        if h == 0:
            yield F(-b, 2 * c), F(-b, 2 * c)
            return
        q = isqrt(h << 144)
        for s in (-1, 1):
            k = -b * 2**72 + s * q
            yield F(k - 1, c << 73), F(k + 1, c << 73)


def positive(p, lo, hi):
    # Isolate roots. The unoriented tiny intervals use a direct absolute bound.
    a, b, c = p
    if not (a or b or c):
        return 0
    ends = val(p, lo), val(p, hi), a + b * (lo + hi) / 2 + c * lo * hi
    if max(ends) <= 0:
        return 0
    if min(ends) >= 0:
        return integral(p, lo, hi)[1]
    cost = 0
    left = lo
    for l, h in roots(p):
        if h <= lo or l >= hi:
            continue
        x = max(left, l)
        y = min(hi, h)
        if x > left and val(p, (x + left) / 2) > 0:
            cost += integral(p, left, x)[1]
        cost += max(0, y - x) * 2 * sum(map(abs, p))
        left = max(left, y)
    if left < hi and val(p, (hi + left) / 2) > 0:
        cost += integral(p, left, hi)[1]
    return cost


def budget(law, chart):
    n = chart.n
    u = law["weights"]
    active = []
    upper = [0] * n
    for piece, (lo, hi) in zip(chart.p, chart.ends, strict=True):
        a = []
        for j, q in enumerate(piece):
            if any(q):
                upper[j] += integral(q, lo, hi)[1]
                a.append((j, [v / u[j] for v in q]))
        active.append(a)
    require(
        all(0 < w <= F(v, S) for w, v in zip(upper, u, strict=True)), "upper masses"
    )
    costs = []
    for row in law["rows"]:
        total = 0
        for side in row:
            for weights in side:
                if not any(weights):
                    continue
                for pieces, (lo, hi) in zip(active, chart.ends, strict=True):
                    a = [(weights[j], p) for j, p in pieces if weights[j]]
                    if not a:
                        continue
                    p = [sum(x * y[k] for x, y in a) for k in range(3)]
                    total += ceil(10**29 * positive(p, lo, hi))
        costs.append(F(total, 10**29))
    return costs
