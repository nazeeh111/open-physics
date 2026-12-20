"""Bounds at fixed latitude, the total error and the finite sign test."""

from fractions import Fraction as F
from math import comb, isqrt, lcm

from legendre import CAP, ORIGINAL, RHO, ROOT70, C, need

T = F(31, 10000)
E = F(36, 10**9)
Z = F(10939, 10**9)
B = F(128)
LIMIT = F("0.6923157")
KG = F("1.44442773")
UP = [
    F(s)
    for s in (
        "0.000665943085",
        "0.000000108028",
        "0.00000003404",
        "0.00000000695",
        "0.00000006405",
        "0.000000004932",
    )
]


def weights(c):
    # For degrees 3,5,...,21. Constants are independent of the pole.
    w = []
    for n, y in zip(range(3, 22, 2), c, strict=True):
        den = 1 - T * (n * (n + 1) * y) ** 2
        need(den > 0)
        w.append((2 * n + 1) * y * y / den)
    nonzero = sum(n * (n + 1) * v / 4 for n, v in zip(range(3, 22, 2), w))
    need(nonzero < 106)
    return w


def bernstein(w):
    # A polynomial in t=z^2. Coefficients of P_n'(z) by Rodrigues.
    f = [F(0)] * 22
    for n, v in zip(range(3, 22, 2), w):
        a = [
            F((-1) ** i * (n - 2 * i) * comb(n, i) * comb(2 * n - 2 * i, n), 2**n)
            for i in reversed(range(n // 2 + 1))
        ]
        need(sum(a) == n * (n + 1) // 2)
        for i, x in enumerate(a):
            for j, y in enumerate(a):
                f[i + j] += v * x * y
                f[i + j + 1] -= v * x * y
    # Conversion to Bernstein degree 21, then exact midpoint subdivision.
    g = [
        sum(f[i] * F(comb(j, i), comb(21, i)) for i in range(j + 1)) for j in range(22)
    ]
    D = lcm(*(x.denominator for x in g))
    q = [int(x * D) for x in g]

    def visit(c, d, m):
        if m == 0:
            return F(max(c), d)
        left, right = [], []
        for k in range(22):
            left.append(c[0] << (21 - k))
            right.append(c[-1] << (21 - k))
            c = [x + y for x, y in zip(c, c[1:])]
        return max(visit(left, d << 21, m - 1), visit(right[::-1], d << 21, m - 1))

    bound = visit(q, D, 6)
    print("Zonal derivative square upper times 10^9", -(-bound * 10**9 // 1))
    need(bound < F("127.812") < B)


def other_derivative(c):
    # P_l(cos theta) as a symmetric Laurent polynomial, then square its derivative.
    scale = 10**20
    polys = {}
    for k, z in zip(range(3, 22, 2), c):
        lam = (2 * k + 1) * z * z / (1 - T * (k * (k + 1) * z) ** 2)
        for i in range(k + 1):
            for j in range(k + 1):
                n = k - 2 * i
                m = k - 2 * j
                u = (
                    comb(2 * i, i)
                    * comb(2 * (k - i), k - i)
                    * comb(2 * j, j)
                    * comb(2 * (k - j), k - j)
                )
                key = abs(n + m)
                polys[key] = polys.get(key, F(0)) - lam * n * m * F(u, 16**k)
    need(sum(polys.values()) == 0)
    from cosine import GRID, S, circle

    grid = circle()
    values = [(j, x * scale // 1) for j, x in polys.items()]
    peak = max(
        sum(grid[(i * j) % (4 * GRID)] * x for j, x in values) for i in range(GRID + 1)
    )
    curve = sum(j * j * abs(x) for j, x in polys.items())
    extra = F(len(values), scale) + 2 * F(sum(abs(x) for j, x in values), S * scale)
    need(F(peak, S * scale) + extra + F(309, 1000 * GRID**2) * curve < B)
    need(
        sum(
            (2 * k + 1) * k * (k + 1) * z * z / (1 - T * (k * (k + 1) * z) ** 2)
            for k, z in zip(range(3, 22, 2), c)
        )
        < 424
    )


def compare(y, up=UP):
    v, o, d, m, i, j = up
    beta = RHO + y * (1 - v)
    need(1 < beta < F("1.001") and 0 < y < F(".102119"))
    need(
        RHO + y < F("1.001")
        and F(3, 4) * F("1.001") ** 2 + F("0.678") ** 2 / 4 < F(".94") ** 2
    )
    need(max(map(abs, C)) < F(".678"))
    need(
        max(
            abs(u / c - F(".999937") * x)
            for u, x in zip(C, ORIGINAL)
            for c in (beta, RHO + y)
        )
        < F(".000727")
    )
    top = F("1.001")
    norm2 = d * d + 2 * m * E + E * E
    extra2 = 3 * (y * Z + top * j) ** 2 / (1 - 4 * top**2 * T) + norm2 / T + B * i * i
    tol = F(isqrt(extra2 * 10**56 // 1) + 1, 10**28)
    error = F(1, 10**14) + o / 4 + tol
    target = (CAP + error) / beta
    print(
        "Beta floor",
        beta * 10**16 // 1,
        "joint error ceiling",
        -(-tol * 10**16 // 1),
        flush=True,
    )
    print(
        "Visibility ceiling",
        -(-target * 10**16 // 1),
        "reciprocal floor",
        10**16 // target,
        flush=True,
    )
    return target


def square_test():
    # The last comparison by clearing the square root and using the rounded constants.
    h, p, l, r, s, t = UP
    b = F("0.102") / F("0.9994182859735758") ** 2
    low = F("1.0000507679")
    need(F("0.898") + b * (1 - h) > low)
    need(F("0.000010939") == 11 * F("0.000000634") + 10 * F("0.0000003965") == Z)
    free = F("0.000002303")
    d = F(1001, 1000)
    left = (free**2 - B * s * s) * T - l * l - E * E - 2 * r * E
    need((1 - (2 * d) ** 2 * T) * left > 3 * T * (d * t + Z * b) ** 2)
    need(low * LIMIT > CAP + F(1, 10**14) + p / 4 + free)
    need(LIMIT * KG < 1 and KG < F(250, 173))


def finite(c):
    from geometry import PI, Q

    from cells import CONFIG, D, count

    pi = F("3.1416")
    need(F("3.14159") < F(PI[0], Q) < F(PI[1], Q) < pi)
    need(
        sum(
            (2 * n + 1) * (n + F(1, 2)) ** 2 * abs(y)
            for n, y in zip(range(3, 22, 2), c, strict=True)
        )
        < 730
    )
    need(D == 10**24 and CONFIG == {570000: 470, 2450000: 978})
    for N, v in [(570000, F("0.692317")), (2450000, F("0.692316"))]:
        q = CONFIG[N]
        a = count(N)
        need(len(a) == q and min(a) > 0 and sum(a) == N)
        need(4 * q * F("0.000005") < 1)
        error = F(N * N, D)
        delta = pi**2 / (24 * q * q)
        value = 1 - delta - 730 * delta**2 - error
        slack = v * value - LIMIT - error
        print(
            "Size",
            N,
            "last ring",
            a[-1],
            "slack above sign bound times 10^15, floor",
            slack * 10**15 // 1,
            flush=True,
        )
        need(slack > 0)
        # A second comparison in terms of an integral denominator.
        u, w = delta.numerator, delta.denominator
        need(
            v * (D * (w * w - u * w - 730 * u * u) - w * w * N * N)
            > w * w * (D * LIMIT + N * N)
        )


def check():
    bernstein(weights(C))
    other_derivative(C)
    price = compare((1 - RHO) / ROOT70**2)
    need(price < LIMIT)
    square_test()
    finite(C)


if __name__ == "__main__":
    check()
