"""Second completion of the two-dimensional quadratic bound. No numerical solver."""

from fractions import Fraction as Q
from math import isqrt, lcm

import meridian
from meridian import GRID as G
from meridian import TRUNCATE as N
from meridian import ceil, radical, scalar, secants, verify
from reverse import factor


def high(a, b):
    return -(-a // b)


def scaled(z):
    return ceil(z * G)


def positive(data, A):
    X = [[0] * 6 for _ in range(6)]
    Y = [[0] * 6 for _ in range(6)]
    money = 10**10
    verify(len(data) == 13, "matrix count")
    for j, L in enumerate(data):
        if j < 12:
            m = 2 * j if j < 6 else 2 * (j - 6) + 1
            p = [[q * int(1 + bool(m)) for q in row] for row in A[m]]
        else:
            p = [
                [2 * (x - y) for x, y in zip(a, b, strict=True)]
                for a, b in zip(A[1], A[-1], strict=True)
            ]
        Z = X if j < 6 else Y
        verify(len(L) == 6 and all(len(t) == 6 for t in L), "price matrix")
        for i, r in enumerate(L):
            for k, v in enumerate(r):
                verify(type(v) is int, "price integer")
                Z[i][k] += v
        for sign in (-1, 1):
            H = [
                [Q(x, money) - sign * y for x, y in zip(a, b, strict=True)]
                for a, b in zip(L, p, strict=True)
            ]
            d = lcm(*(q.denominator for r in H for q in r))
            factor([[int(v * d) for v in r] for r in H], ("spherical secants", j, sign))
    return X, Y


def interval(test, t, index, S, limit, curv, rem, E, error):
    T = 2 * S * (index + 1) / t
    radius = radical(2 * T)
    R = radical(T)
    D = S * (t - index) / t
    verify(
        radius <= Q(9, 50) and (2 * Q(92, 1000) / (1 + Q(92, 1000) ** 2)) ** 2 >= 2 * T,
        "latitude",
    )
    beta = Q(test, 1000)
    extra = error + sum(curv[i] * radius**i for i in range(4, N))
    x = beta - Q(331, 500) - Q(7, 25) * T - extra / 4
    y = beta - Q(29, 100) - Q(353, 25) * T - extra
    z = Q(23, 5) * T + extra / 2
    verify(x > 0 and x * y > z * z, "positive penalty")
    # All terms in the inverse on nonnegative data can be rounded up.
    h = x * y - z * z
    i00 = scaled(y / (2 * h))
    i11 = scaled(x / (2 * h))
    i01 = scaled(z / h)

    def bound(A, B):
        return high(i00 * A * A + i01 * A * B + i11 * B * B, G * G)

    def residual(row):
        p = Q(0)
        for v in row[::-1]:
            p = p * T + v
        return scaled(p * R + radical(Q(2)) * rem(radius))

    first, second = map(residual, E)
    cap = int(limit * G)
    verify(bound(first, second) < cap, ("pure derivative", S, index))
    b = scaled(beta)
    add = scaled(error)
    coeff = [scaled(radius**j) for j in range(N)]
    rate = [scaled(R), scaled(T)] + [scaled(radius**j / j) for j in range(3, N + 1)]
    n, d = D.numerator, D.denominator

    def act(v):
        return high(sum(a * b for a, b in zip(v, coeff, strict=True)), G) + add

    def test_vertex(cost, price, a, p, q):
        term = high(sum(x * y for x, y in zip(rate, a, strict=True)), G) + add
        A = first + high(n * act(p), d)
        B = second + high(n * act(q), d)
        top = bound(A, B) + high(n * (b - cost + term + high(n * price, d)), d)
        verify(top < cap, ("secant price", S, index))
        return cap - top

    return test_vertex


def charge(costs, x):
    return sum(
        a * b * c
        for i, (u, a) in enumerate(zip(costs, x, strict=True))
        for b, c in zip(u, x, strict=True)
    )


def rows(A, F, prices):
    k = lcm(
        *(Q(a).denominator for b in A for r in b for a in r),
        *(v.denominator for v in F),
    )
    M = [[[int(c * k) for c in row] for row in a] for a in A]
    field = [int(v * k) for v in F]
    poly = meridian.basis(1)
    g = lcm(*(c.denominator for row in poly for c in row))
    coeff = [[int(v * g) for v in r] for r in poly[::2]]
    for v in secants():
        h = v[0]
        x = v[1:7]
        y = v[7:13]
        cost = G * sum(a * b for a, b in zip(x, field, strict=True)) // (h * k)
        p = high(G * (charge(prices[0], x) + charge(prices[1], y)), 4 * h * h * 10**10)
        U = []
        for m, b in enumerate(M):
            odd = m % 2 or m == 12
            val = meridian.project(b, [y if odd else x])
            vec = [0] * N
            if odd:
                for j, r in enumerate(meridian.project(coeff, meridian.adjoint(val))):
                    vec[2 * j] = r[0]
            else:
                for j, r in enumerate(val):
                    vec[2 * j + 1] = r[0] * g
            U.append(vec)
        d = g * k * h

        def sq(x, d=d):
            return 1 + isqrt((x * G * G) // (d * d))

        P = []
        Q2 = []
        T = []
        for j, vec in enumerate(zip(*U, strict=True)):
            c = [abs(n) for n in vec]
            if j == 0:
                P.append(high(G * c[7], d))
                Q2.append(sq(sum(c[i] ** 2 for i in (1, 3, 5, 7, 12, 9, 9, 11, 11))))
                T.append(sq(c[3] ** 2 + c[5] ** 2))
            elif j == 1:
                w = {i: vec[abs(i)] for i in range(-10, 11, 2)}

                def coeff2(a, w=w):
                    return abs(sum(x * w.get(a - i, 0) for i, x in w.items()))

                h0 = coeff2(0)
                t = min(4 * h0, h0 + max(coeff2(6), coeff2(10)) + coeff2(8) + coeff2(2))
                P.append(high(sq(2 * (c[2] ** 2 + (c[4] + c[10]) ** 2)), 4))
                Q2.append(high(sq(t), 2))
                T.append(high(G * (c[0] + c[2] + c[8] + max(c[6], c[10])), 4 * d))
            else:
                t = sq(
                    c[0] ** 2 + c[1] ** 2 + c[12] ** 2 + 2 * sum(v * v for v in c[2:12])
                )
                P.append(high(t, 2))
                Q2.append(t)
                T.append(high(G * max(c), d))
        yield cost, p, T, P, Q2


def check(data):
    A, F, c, rem, eps, pad = scalar()
    verify((data["parts"], data["origin"]) == (4, 92), "control grid")
    P = positive(data["matrices"], A)
    items = []
    for t, Ns, k, v in zip(data["tests"], (96, 12), (8, 2), (11500, 64), strict=True):
        verify(len(t) == Ns, "radial cells")
        for j, y in enumerate(t):
            items.append(interval(y, Ns, j, Q(k, 1000), Q(v, 10**9), c, rem, eps, pad))
    small = G
    count = 0
    for row in rows(A, F, P):
        small = min(small, min(u(*row) for u in items))
        count += len(items)
    verify(count == 209088, "tensor product")
    print(
        "Independent secant tests", count, "minimum slack times 2^62", small, flush=True
    )
