#!/usr/bin/env python3
"""Independent rational verification of the estimates in the rotational symmetry section.

Uses only the standard library and the pinned table of height prices.
Run with Python 3.10+. The script writes no results to disk.
"""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import zip_longest
from math import comb, factorial, isqrt, lcm
from pathlib import Path
import json


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


D = Q(33, 200)
ALPHA = 1 - D
KAPPA = Q(82, 100)
PAY = Q(95, 100)
ODD_LIMIT = Q(331, 500)
PRICES_HASH = "e59ac0d8fc0115769669b077f9116b31dd402064728a36b3240df2a86c47ff2b"
LAM = (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
EDGES = tuple(Q(i, 100) for i in (0, 54, 68, 79, 84, 100))
SLOPES = (Q(0), Q(17, 100)) + tuple(D * (EDGES[i] + EDGES[i + 1]) for i in range(2, 5))
TABLE = (980912, 994660, 998419, 997814, 1000000)


def prices():
    path = Path(__file__).resolve().with_name("rotations.json")
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == PRICES_HASH, "unrecognized prices")
    h = json.loads(raw)
    check(len(h) == 4, "price groups")
    h.append([[122800, 116800, 73200, 30400, 6700]] * 8)
    for group in h:
        check(len(group) == 8, "height bins")
        for row in group:
            check(
                len(row) == 5
                and all(type(t) is int and t > 0 for t in row)
                and all(t >= u for t, u in zip(row, row[1:])),
                "Abel weights",
            )
    return h


def ceiling(x, scale=10**9):
    return -((-x * scale) // 1)


def plus(p, q):
    return [a + b for a, b in zip_longest(p, q, fillvalue=Q(0))]


def multiply(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def horner(p, x):
    y = Q(0)
    for a in reversed(p):
        y = y * x + a
    return y


def legendre_kernel():
    # Legendre recurrence in monomials of the actual dot product.
    p = [[Q(1)], [Q(0), Q(1)]]
    for l in range(2, 12):
        p.append(
            plus(
                [Q(0)] + [t * (2 * l - 1) / l for t in p[-1]],
                [-t * (l - 1) / l for t in p[-2]],
            )
        )
        check(sum(p[-1]) == 1, "Legendre normalization")
    k = [Q(0)] * 12
    for l, v in zip(range(1, 12, 2), LAM, strict=True):
        k = plus(k, [t * Q((2 * l + 1) * v, 10**8) for t in p[l]])
    check(not any(k[::2]), "odd kernel")
    check(sum(k[n] / (n + 2) for n in range(1, 12, 2)) == 1, "coordinate score")
    return k


def kernel_matrix(k, m):
    # Expand (zt + sqrt((1-x)(1-y)) cos(phi))^n, x=z^2, y=t^2.
    # Extract exp(i*m*phi), then factor out
    # (zt)^(1-m%2) * ((1-x)(1-y))^(m/2). Remaining basis is 1,x,x^2,...
    dim = (11 - m) // 2 + 1
    A = [[Q(0)] * dim for _ in range(dim)]
    for n in range(1, 12, 2):
        for r in range(m, n + 1, 2):
            j = (r - m) // 2
            offset = (n - r) // 2
            c = k[n] * comb(n, r) * comb(r, j) / 2**r
            for a in range(j + 1):
                for b in range(j + 1):
                    A[offset + a][offset + b] += (
                        c * (-1) ** (a + b) * comb(j, a) * comb(j, b)
                    )
    return A


def field(A):
    B = [sum(c / (2 * j + 2) for j, c in enumerate(row)) for row in A]
    H = sum(c / (2 * j + 2) for j, c in enumerate(B))
    check(H == Q(36280087644741, 52428800000000) < Q(691990, 10**6), "H")
    # B' is a positive linear polynomial on [0,1] plus x^2 times
    # a positive quadratic (negative discriminant).
    _, a, b, c, d, e = B
    check(
        min(a, a + 2 * b) > 0 and e > 0 and (4 * d) ** 2 < 4 * 3 * c * 5 * e,
        "B increasing",
    )
    check(1 <= B[0] < sum(B) <= 3, "range of B")
    print("Hemisphere", H, "target gap", Q(173, 250) - H, flush=True)
    return B, H


def odd_box_bound(A, m):
    # Interval Horner evaluation of the *unsquared* residual polynomial.
    # Remaining factors (1-x)^m (1-y)^m are decreasing in x and y.
    def interval_step(lo, hi, a, b):
        return lo * (a if lo >= 0 else b), hi * (b if hi >= 0 else a)

    stack = [(Q(0), Q(1), Q(0), Q(1), 0)]
    count, depth, worst = 0, 0, Q(0)
    while stack:
        a, b, c, d, h = stack.pop()
        lo = hi = Q(0)
        for row in reversed(A):
            u = v = Q(0)
            for coeff in reversed(row):
                u, v = interval_step(u, v, c, d)
                u += coeff
                v += coeff
            lo, hi = interval_step(lo, hi, a, b)
            lo += u
            hi += v
        bound = max(lo**2, hi**2) * ((1 - a) * (1 - c)) ** m
        if bound < ODD_LIMIT**2:
            count += 1
            worst = max(worst, bound)
            depth = max(depth, h)
        else:
            check(h < 18, ("unresolved odd box", m, a, b, c, d))
            for i, j in ((a, (a + b) / 2), ((a + b) / 2, b)):
                for t, u in ((c, (c + d) / 2), ((c + d) / 2, d)):
                    stack.append((i, j, t, u, h + 1))
    print(
        "Order",
        m,
        "boxes",
        count,
        "depth",
        depth,
        "upper * 1e9",
        1 + isqrt((worst * 10**18) // 1),
        flush=True,
    )


def variance(B, H):
    # For u=B(x) the function u^2/((1+D)u-PAY*(2-KAPPA)) is convex
    # (second derivative 2(PAY*(2-KAPPA))^2 / denominator^3).
    values = []
    for j in range(513):
        u = horner(B, Q(j, 512))
        v = (1 + D) * u - PAY * (2 - KAPPA)
        check(v > 0, "positive variance denominator")
        values.append(ceiling(u * u / v, 10**15))
    ratio = (
        D * sum(max(x, y) for x, y in zip(values, values[1:])) / (2 * 512 * 10**15 * H)
    )
    check(ratio < Q(794, 1000), "variance comparison")
    print("Variance ratio upper * 1e9", ceiling(ratio), flush=True)


def reciprocal(B):
    # p(u)=T_14(2-u). For 1<=u<=3, |p(u)|<=1. Thus
    # (p(0)-p(u))/((p(0)-1)*u) >= 1/u, a degree 13 polynomial.
    p, q = [1], [2, -1]
    for _ in range(2, 15):
        p, q = q, plus(multiply([4, -2], q), [-t for t in p])
    check(q[0] > 1, "Chebyshev denominator")
    v = []
    for c in reversed(q[1:]):
        v = plus(multiply(v, B) if v else [], [-c / (q[0] - 1)])
    return v


def moments(B):
    # All integrals of x^k R(B(x)) dx/2 on each price bin, 0<=k<=10.
    # Clear denominators once, retaining the exact Gram upper bound.
    R = reciprocal(B)
    size = len(R) + 10
    d = lcm(*(t.denominator for t in R))
    mult = lcm(*range(1, size + 1))
    denominator = 2 * d * mult * 64**size
    coeff = [int(t * d) for t in R]
    table = [
        [(j * j) ** p * 64 ** (size - p) * (mult // p) for p in range(1, size + 1)]
        for j in range(9)
    ]
    return [
        [
            Q(sum(t * (v - u) for t, u, v in zip(coeff, row[k:], nxt[k:])), denominator)
            for k in range(11)
        ]
        for row, nxt in zip(table, table[1:])
    ]


def product(A, B):
    cols = list(zip(*B))
    return [
        [sum(a * b for a, b in zip(row, col, strict=True)) for col in cols] for row in A
    ]


def normalization(A):
    # On the unweighted hemisphere the eigenvalues for order m must be
    # precisely the retained multipliers, via traces of powers 1,...,dim.
    for m, C in A.items():
        n = len(C)
        mu = [
            sum(
                Q((-1) ** j * comb(m, j), 2 * (t + j + 1 - m % 2) + 1)
                for j in range(m + 1)
            )
            for t in range(2 * n - 1)
        ]
        M = product(C, [[mu[i + j] for j in range(n)] for i in range(n)])
        eig = [Q(l, 10**8) for i, l in enumerate(LAM) if 2 * i + 1 >= m]
        power = M
        for k in range(1, n + 1):
            check(
                sum(power[i][i] for i in range(n)) == sum(l**k for l in eig),
                ("hemisphere normalization", m, k),
            )
            power = product(power, M)
    print("Unweighted Fourier spectra verified for m=0,...,11", flush=True)


def positive_spectrum(M):
    # M has real spectrum, by similarity to the corresponding symmetric
    # form. All coefficients of det(tI+M) positive exclude any root t>=0.
    # Newton identities use exact integer traces after clearing denominators.
    n = len(M)
    d = lcm(*(t.denominator for row in M for t in row))
    T = [[int(d * t) for t in row] for row in M]
    power = T
    traces, elementary = [], [1]
    for k in range(1, n + 1):
        traces.append(sum(power[i][i] for i in range(n)))
        v = sum((-1) ** j * elementary[k - 1 - j] * tr for j, tr in enumerate(traces))
        check(v % k == 0, "Newton division")
        elementary.append(v // k)
        if v <= 0:
            return False
        if k < n:
            power = product(power, T)
    return True


def spectra(A, B, H, h):
    bins = moments(B)
    ntests = 0
    for m in range(0, 11, 2):
        C = A[m]
        n = len(C)
        if m == 0:
            C = [
                [v - B[i] * B[j] / H for j, v in enumerate(row)]
                for i, row in enumerate(C)
            ]
            rows = [[10**5] * 8]
            rho = ALPHA
        else:
            rows = [[row[m // 2 - 1] for row in group] for group in h]
            rho = Q(1)
        for index, weights in enumerate(rows):
            # Gram moments for z (1-x)^(m/2) x^j, x=z^2, with weight 1/(F h).
            values = [
                sum(t * 10**5 / w for t, w in zip(col, weights, strict=True))
                for col in zip(*bins)
            ]
            mu = [
                sum((-1) ** j * comb(m, j) * values[j + i] for j in range(m + 1))
                for i in range(2 * n - 1)
            ]
            Gram = [[mu[i + j] for j in range(n)] for i in range(n)]
            check(positive_spectrum(Gram), ("Gram", m, index))
            M = product(C, Gram)
            for sign in (-1, 1):
                shifted = [
                    [sign * t + rho * (i == j) for j, t in enumerate(row)]
                    for i, row in enumerate(M)
                ]
                check(positive_spectrum(shifted), ("spectrum", m, index, sign))
            ntests += 1
    print(
        "Verified",
        ntests,
        "positive Grams and",
        2 * ntests,
        "spectral inequalities",
        flush=True,
    )


N = 4096
PS = 10**25
CS = 10**21
WS = 10**18


def pi_bounds():
    # atan(1/2)+atan(1/3)=pi/4 by the tangent addition formula.
    # The last term in the partial sum is negative.
    lo = 4 * sum(
        Q((-1) ** j, (2 * j + 1) * a ** (2 * j + 1)) for a in (2, 3) for j in range(48)
    )
    hi = lo + 4 * sum(Q(1, 97 * a**97) for a in (2, 3))
    p, q = (PS * lo) // 1, ceiling(hi, PS)
    check(3 * PS < p < q < 4 * PS and q - p <= 2, "pi enclosure")
    return p, q


def cosines(p, q):
    # Cosine decreases on [0,2]. At the upper and lower angles use
    # alternating Taylor truncations of degrees 26 and 24 respectively.
    denom = factorial(26) * (N * PS) ** 26
    coeff = [
        (-1) ** j * (factorial(26) // factorial(2 * j)) * (N * PS) ** (26 - 2 * j)
        for j in range(14)
    ]

    def numerator(degree, t):
        x, v = t * t, 0
        for u in reversed(coeff[: degree // 2 + 1]):
            v = v * x + u
        return v * CS

    first = []
    for i in range(N // 2):
        lo = numerator(26, i * q) // denom
        hi = -((-numerator(24, i * p)) // denom)
        check(-CS <= lo <= hi <= CS and hi - lo <= 4, ("cosine", i, lo, hi))
        first.append((lo, hi))
    half = first + [(0, 0)] + [(-hi, -lo) for lo, hi in reversed(first)]
    return half + half[-2:0:-1]


def layers(c, q):
    check(N % 512 == 0, "grid compatibility")
    left_right = (
        sum(
            Q(CS + c[j * (N // 512)][1], 2 * CS) / (1 - KAPPA * (j + 1) / 512)
            for j in range(512)
        )
        / 512
    )
    check(left_right < Q(709, 1000), "512 layer cells")
    # Independent quadrature by linear interpolation of cos^2(pi*t/2)/(1-kt).
    # Integral of the second derivative error kernel on a cell = h^3/12.
    pbar = Q(q, PS)
    a = 1 - KAPPA
    M = pbar**2 / (2 * a) + pbar * KAPPA / a**2 + 2 * KAPPA**2 / a**3
    g = [
        ceiling(Q(CS + c[j][1], 2 * CS) / (1 - KAPPA * j / N), WS) for j in range(N + 1)
    ]
    trap = Q(2 * sum(g) - g[0] - g[-1], 2 * N * WS) + M / (12 * N * N)
    check(
        trap < Q(709, 1000) and 2 * ODD_LIMIT * Q(709, 1000) < PAY,
        "nonconstant angular payment",
    )
    print(
        "Layer integral upper * 1e9, stated and trapezoid",
        ceiling(left_right),
        ceiling(trap),
        flush=True,
    )


def half_turn(B, H, h, c, p):
    def wave(i, j):
        lo = c[(j * (N - i)) % (2 * N)][0]
        return -((-4 * (CS - lo) * PS**2 * WS) // (CS * p * p * j * j))

    values = [[wave(i, j) for j in range(1, 6)] for i in range(N + 1)]
    field_primitive = [Q(0)] + [t / (2 * (j + 1) * H) for j, t in enumerate(B)]
    cuts = [horner(field_primitive, Q(j * j, 64)) for j in range(9)]
    mass = [b - a for a, b in zip(cuts, cuts[1:])]
    check(sum(mass) == 1 and min(mass) > 0, "height masses")
    for k, group in enumerate(h):
        a, b, L = EDGES[k], EDGES[k + 1], SLOPES[k]
        den = lcm(ALPHA.denominator * N * N, L.denominator * N, 10**5 * WS)
        a2, b1, d0 = int(den * ALPHA / (N * N)), int(den * L / N), den // (10**5 * WS)
        stop = 3 * N // 4 if k == 4 else N
        base = [i * (a2 * i + b1) for i in range(stop + 1)]

        def maximum(row):
            W = Q(sum(row), 10**5)
            grid = max(
                v + d0 * sum(a * b for a, b in zip(row, values[i], strict=True))
                for i, v in enumerate(base)
            )
            bound = Q(grid, den) + (2 * ALPHA + 4 * W) / (8 * N * N)
            if k == 4:
                # On the entire final quarter the convex bound from
                # R_j(s)<=2(1-s)^2 attains its maximum at the right endpoint.
                t = Q(3, 4)
                left = ALPHA * t * t + L * t + 2 * W * (1 - t) ** 2
                check(max(left, bound) < ALPHA + L, "s=1 dominates on last row")
                return ALPHA + L
            return bound

        scores = {tuple(row) for row in group}
        scores = {row: maximum(row) for row in scores}
        cost = max(D * x * x - L * x for x in (a, b))
        total = cost + sum(
            t * scores[tuple(row)] for t, row in zip(mass, group, strict=True)
        )
        check(total <= Q(TABLE[k], 10**6), ("angular table", k))
        print("Means", a, b, "upper * 1e9", ceiling(total), flush=True)


def main():
    h = prices()
    k = legendre_kernel()
    A = {m: kernel_matrix(k, m) for m in range(12)}
    B, H = field(A[0])
    normalization(A)
    for m in (7, 9, 11):
        odd_box_bound(A[m], m)
    variance(B, H)
    spectra(A, B, H, h)
    p, q = pi_bounds()
    c = cosines(p, q)
    layers(c, q)
    half_turn(B, H, h, c, p)
    print("Independent rational comparisons passed.")


if __name__ == "__main__":
    main()
