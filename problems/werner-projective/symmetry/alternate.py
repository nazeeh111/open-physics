"""Independent projection, moment and price calculations.

This path uses orthogonality to change bases, integer determinants, and a
roots-of-unity quadrature that is exact for the Taylor truncation.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, lcm

from spectral import PI, S, cc, check

U = 10**12
N = 1 << 52
P = Q(PI + 1, S)
L = range(1, 12, 2)
W = [
    Q(y, 10**8) for y in (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
]


def dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def derive(a):
    return [(k + 1) * x for k, x in enumerate(a[1:])]


def factor(a):
    return [x - y for x, y in zip(a + [0, 0], [0, 0] + a)]


def integral(a, b):
    return sum(
        x * y * Q(1, i + j + 1)
        for i, x in enumerate(a)
        for j, y in enumerate(b)
        if (i + j) % 2 == 0
    )


def legendre():
    pol = [[Q(1)], [Q(0), Q(1)]]
    for j in range(2, 12):
        pol.append(
            [
                ((2 * j - 1) * x - (j - 1) * y) / j
                for x, y in zip([0] + pol[-1], pol[-2] + [0, 0])
            ]
        )
    return pol[1::2]


leg = legendre()
base = [[p[:] for p in leg], [[-q / l for q in derive(p)] for l, p in zip(L, leg)]]
norm = [[Q(2 * l + 1) for l in L], [Q((2 * l + 1) * l, l + 1) for l in L]]


def change(p, m):
    if m % 2:
        p = factor(p)
    return [a * integral(p, b) for a, b in zip(norm[m % 2], base[m % 2])]


@lru_cache(None)
def matrix(m):
    A = [[Q(0)] * 6 for _ in L]
    for l, v, p in zip(L, W, leg):
        if l < m:
            continue
        for _ in range(m):
            p = derive(p)
        for _ in range(m // 2):
            p = factor(p)
        coords = change(p, m)
        v *= Q((2 * l + 1) * factorial(l - m), factorial(l + m))
        for i in range(6):
            for j in range(6):
                A[i][j] += coords[i] * coords[j] * v
    return A


def falling(s):
    p = [Q(1)]
    for _ in range((s - 1) // 2):
        p = factor(p)
    return change(p, 1)


def definite(q):
    mult = lcm(*(x.denominator for h in q for x in h))
    z = [[int(x * mult) for x in row] for row in q]
    check(all(len(w) == 6 for w in z) and len(z) == 6)
    check(z == [list(r) for r in zip(*z)])
    prev = 1
    for k in range(6):
        val = z[k][k]
        check(val > 0)
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                z[i][j], rem = divmod(z[i][j] * val - z[i][k] * z[k][j], prev)
                check(rem == 0)
        prev = val


@lru_cache(None)
def tests(s, co, g0, g):
    e = []
    for b, a in enumerate(co):
        T = [[0] * 6 for _ in L]
        check(len(a) == 21)
        u = list(a)
        for j in range(5, -1, -1):
            for i in range(5, j - 1, -1):
                T[i][j] = T[j][i] = Q(u.pop(), U)
        definite(T)
        e.append(T)
        c = (-1) ** (b % 2)
        for m in range(s * (b // 2), 12, 2 * s):
            q = matrix(m)
            M = [[x - c * y for x, y in zip(row, v)] for row, v in zip(T, q)]
            if b == 0 and m == 0:
                M[0][0] += g0
            if m == s and b == (3 if s == 3 else 2):
                v = falling(s)
                for i in range(6):
                    for j in range(6):
                        M[i][j] += g * v[i] * v[j]
            definite(M)
    return e


def fourier():
    # P_l(sin t) from the generating function. Differentiate in angle.
    result = []
    for j in [0, 1]:
        for l in L:
            row = [Q(0)] * 7
            for k in range((l + 1) // 2):
                b = l - 2 * k
                a = Q(
                    2 * (-1) ** (b // 2) * comb(2 * k, k) * comb(2 * l - 2 * k, l - k),
                    4**l,
                )
                if j:
                    a *= -Q(b, l)
                row[(b + 1) // 2] += a / 2
                if j or b > 1:
                    row[(b - 1) // 2] += a / 2
            check(sum(map(abs, row)) <= 1)
            result.append(row)
    return result


TR = fourier()
PRIM = [[Q(0) if j == 0 else c / (2 * j) for j, c in enumerate(row)] for row in TR]


def cis(y):
    check(abs(y) <= 3 * S)
    c = t = S
    ss = q = y
    u = y * y
    for k in range(2, 58, 2):
        t = -t * u // (S * S * (k - 1) * k)
        q = -q * u // (S * S * k * (k + 1))
        c += t
        ss += q
    return c, ss


def roots(h, s, beta, gamma):
    check(1 <= len(h) <= 24 and sum(map(abs, h)) * 10 <= 11 * U)
    n = 16 * (2 * len(h) - 1) + 1
    # Exact for every even frequency through 61 * degree(h) + 3.
    # Expand the integrand cos(t) Q(t) to order 60 and integrate once.
    check(4 * n > 61 * (2 * len(h) - 1) + 3)
    check(Q(12**61, factorial(62)) * Q(11, 10) ** 62 < Q(1, 10**17))
    step = 2 * n
    total = [[0] * 14 for k in range(1 + 11 // s)]

    def C(j):
        return cc(j % (4 * step), 2 * step)

    for u in range(1, 2 * n, 2):
        t = sum(v * C(j * u) for j, v in zip(range(1, 2 * len(h), 2), h)) // U
        c, d = cis(2 * t)
        rows = [0] * 7 + [t] + [0] * 6
        p, q = S, 0
        for i in range(1, 7):
            p, q = (p * c - q * d) // S, (p * d + q * c) // S
            rows[i] = S - p
            rows[i + 7] = q
        for k, acc in enumerate(total):
            v = C(k * u)
            for i, x in enumerate(rows):
                acc[i] += x * v
    arr = []
    value = Q(0)
    for k, row in enumerate(total):
        m = k * s
        x = [Q(v, n * S * S) for v in row]
        t = []
        for j in range(6):
            if k % 2:
                z = dot(PRIM[j + 6], x[7:]) + TR[j + 6][0] * x[7]
            else:
                z = dot(PRIM[j], x[:7])
            if k == 0:
                z -= sum(c / (1 + a) for a, c in enumerate(leg[j]))
            t.append(-z)
        u = falling(s)
        if k == 0:
            R = t[0]
        if k == 1:
            Y = -dot(t, u)
        M = matrix(m)
        check(max(sum(map(abs, r)) for r in M) < 60)
        check(max(map(abs, t)) < 2)
        v = [dot(r, t) * ((1 + (k > 0)) * (-1 if s == 3 and k % 2 else 1)) for r in M]
        value += dot(v, t)
        if k == 0:
            v[0] -= beta / 2
        if k == 1:
            v = [a + gamma * b for a, b in zip(v, u)]
        arr.append(v)
    return R, Y, value, arr
