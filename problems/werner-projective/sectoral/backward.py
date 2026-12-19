"""Independent integer replay with homogeneous polynomials, beta integrals and Gram residuals."""

import gzip
import hashlib
import json
import struct
import sys
import time
from base64 import b64decode
from fractions import Fraction as Q
from functools import lru_cache
from itertools import chain, pairwise
from math import comb, factorial, isqrt, lcm
from pathlib import Path


def require(x, message="audit failed"):
    if not x:
        raise ArithmeticError(message)


def times(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return tuple(c)


def plus(a, b):
    require(len(a) == len(b))
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


@lru_cache(None)
def pw(a, n):
    if n == 0:
        return (1,)
    return times(pw(a, n - 1), a)


def interval_weights(A, B, D, C):
    # x=(B-(B-A)s)/D. Expand (1+x^2)^(-p) around 1+(B/D)^2.
    n0 = len(C) - 1
    p = n0 // 2 + 2
    # The beta integrals have integer numerators with denominator (Ntot)!.
    K = 152
    Z = D**2 + B**2
    h = B - A
    r = Q(B * B - A * A, Z)
    require(0 < r < Q(1, 2))
    err = Q(comb(K + p, p - 1)) * r ** (K + 1) / (1 - r * Q(K + p + 1, K + 2))
    terms = [0] * (2 * K + 1)
    for j in range(K + 1):
        n = Z ** (K - j) * comb(j + p - 1, p - 1)
        for i, v in enumerate(pw((2 * B * h, -h * h), j)):
            terms[i + j] += n * v
    shape = times(terms, (D * D - B * B, 2 * B * h, -h * h))
    N = 2 * K + n0 + 3
    Y = factorial(N)
    q = 2 * h * D ** (2 * p - 3)
    den = Z ** (K + p) * Y
    fac = [factorial(k) for k in range(N + 1)]
    mul = [Y // fac[n0 + 1 + j] for j in range(len(shape))]
    unit = 10**28
    ans = []
    for i, coeff in enumerate(C):
        z = sum(v * fac[n0 - i + j] * mul[j] for j, v in enumerate(shape))
        lower = coeff * Q(q * z * fac[i], den)
        upper = lower + coeff * Q(2 * h, D) * Q(D * D, Z) ** p * err / (
            (n0 + 1) * comb(n0, i)
        )
        a = int(lower * unit)
        b = int(upper * unit) + 1
        require(0 < a <= b <= a + 2, ("beta integral", i, float(upper - lower)))
        ans.append((Q(a, unit), Q(b, unit)))
    total = Q(2 * B * D, D * D + B * B) - Q(2 * A * D, D * D + A * A)
    require(sum(a for a, b in ans) <= total <= sum(b for a, b in ans))
    return ans


class Strip:
    def __init__(self, a, b, k, order):
        D = lcm(a.denominator, b.denominator)
        A = int(a * D)
        B = int(b * D)
        S = (1, 1)
        delta = (1 + a * a, 2 + 2 * a * b, 1 + b * b)
        y = (2 * a, 2 * (a + b), 2 * b)
        v = (1 - a * a, 2 * (1 - a * b), 1 - b * b)
        self.C = pw(delta, order)
        self.w = interval_weights(A, B, D, self.C)

        def rel(x):
            require(len(x) == 2 * order + 1)
            return tuple(Q(r, t) for r, t in zip(x, self.C))

        # Solid spherical harmonics from the three-term recursion.
        P = {(0, 0): (1,)}
        for m in range(order + 1):
            if m:
                P[m, m] = scale(1 - 2 * m, times(P[m - 1, m - 1], v))
            if m < order:
                P[m + 1, m] = scale(2 * m + 1, times(P[m, m], y))
            for l in range(m + 2, order + 1):
                X = scale(2 * l - 1, times(y, P[l - 1, m]))
                Z = scale(-l - m + 1, times(pw(delta, 2), P[l - 2, m]))
                P[l, m] = scale(Q(1, l - m), plus(X, Z))
        self.data = {
            (l, m): rel(times(x, pw(delta, order - l)))
            for (l, m), x in P.items()
            if l % 2
        }
        for m in range(3, min(5, order) + 1, 2):
            self.data[m] = rel(times(pw(v, m), pw(delta, order - m)))
        t = (k + 1) // 2
        self.data["h"] = (
            rel(times(pw(S, 2 * t - k), pw(delta, order - t)) + (0,) * k)
            if not A
            else (Q(0),) * (2 * order + 1)
        )
        self.data["zh"] = (
            rel(times(y, times(pw(S, 2 * t - k), pw(delta, order - 1 - t))) + (0,) * k)
            if not A
            else (Q(0),) * (2 * order + 1)
        )


@lru_cache(None)
def cosine(n):
    # n=P/2. Isolate the largest zero of U_(n-1) using a dyadic interval.
    # cos(pi/n)>1-8/n^2>cos(2*pi/n) by sin x >=2x/pi on [0,pi/2].
    require(n >= 12)
    W = 2**157
    hi = W
    lo = W - (8 * W // (n * n))

    def test(y):
        a, b = 0, 1
        for j in range(1, n):
            a, b = b, 2 * y * b - W * W * a
        return b

    require(test(lo) < 0 < test(hi))
    while hi - lo > 1:
        y = (lo + hi) // 2
        if test(y) < 0:
            lo = y
        else:
            hi = y
    unit = 10**40
    require(unit * n * n < W)
    # |T'_k| <= k^2. The total error including flooring is under two units.
    res = [unit]
    a, b = 1, lo
    for k in range(1, n + 1):
        res.append((b * unit) // (W**k))
        a, b = b, 2 * lo * b - W * W * a
    return (res + res[-2:0:-1]), unit


def gram(H, unit):
    # Construct an integer lower triangular factor for the reversed, shifted matrix.
    # Certify positive definiteness by direct strict diagonal dominance of the residual.
    n = len(H)
    require(unit % 10**6 == 0)
    shift = unit // 10**6
    G = []
    DD = [0] * n
    for i in range(n):
        v = []
        row = H[n - 1 - i]
        for j in range(i):
            t = row[n - 1 - j]
            w = G[j]
            for k, a in enumerate(w[:-1]):
                t -= a * v[k]
            r, b = divmod(t, w[-1])
            v.append(r)
            DD[i] -= b
            DD[j] -= b
        d = row[n - 1 - i] - sum(a * a for a in v)
        require(d > shift, ("factor", i, d / unit))
        e = isqrt(d - shift)
        DD[i] += d - e * e
        G.append(v + [e])
    require(min(DD) > 0, ("residual", min(DD)))
    return min(DD)


@lru_cache(None)
def strips(knots, J, order):
    return [Strip(a, b, J, order) for a, b in pairwise(knots)]


def check_data(path, verbose=False):
    meta = json.loads(path.read_text())
    numbers = gzip.decompress(b64decode("".join(meta["blocks"]), validate=True))
    require(meta["sha256"] == hashlib.sha256(numbers).hexdigest())
    P = meta["period"]
    K = P // 2
    S = meta["scale"]
    J = meta["taper"]
    require(P == 2 * K and K >= 12 and meta["degree"] in (6, 22) and J == 1 and S > 0)
    knots = list(map(Q, meta["split"]))
    require(knots[0] == 0 and knots[-1] == 1 and all(a < b for a, b in pairwise(knots)))
    order = meta["degree"] // 2
    panels = strips(tuple(knots), J, order)
    f = {i: sum((p.data[i] for p in panels), ()) for i in panels[0].data}
    w = list(chain.from_iterable(p.w for p in panels))
    n = len(w)
    require(len(numbers) == 8 * n * n * 2 * (K + 1))
    table = []
    for i in range(n):
        r = []
        for sign in range(2):
            r.append(
                [
                    struct.unpack_from(
                        "<" + str(n) + "q",
                        numbers,
                        8 * n * ((2 * i + sign) * (K + 1) + j),
                    )
                    for j in range(K + 1)
                ]
            )
        table.append(r)
    tilt = Q(meta["tilt"])
    h3, h5, c, rho = map(Q, (meta[j] for j in ["h3", "h5", "core", "rho"]))
    require(0 < rho < Q(199, 200) and c > 0 and min(h3, h5) >= 0)
    s = (Q(0), Q(309, 2000) if order == 11 else Q(219, 1000))
    require(len(s) == 2 and 0 <= s[0] <= s[1] <= Q(1, 2))
    b = list(map(Q, meta["affine"]))
    require(len(b) == (order + 1) // 2)
    mu = {
        1: Q(1),
        3: Q(-67987023, 10**8),
        5: Q(49052272, 10**8),
        7: Q(-2563261, 10**7),
        9: Q(922306, 10**7),
        11: Q(-1777802, 10**8),
    }
    if order == 3:
        mu = {1: Q(1), 3: Q(-7, 10)}
    z = f[1, 0]
    h = f["h"]
    zh = f["zh"]
    require(min(h) >= 0 and max(h) <= 1 and max(zh[i] - z[i] for i in range(n)) <= 0)
    h0 = {
        l: Q((-1) ** (l // 2) * comb(l - 1, l // 2), 2 ** (l - 1) * (l + 1)) for l in mu
    }
    energy = sum(mu[l] * (2 * l + 1) * h0[l] ** 2 for l in mu)
    require(
        energy == (Q(36280087644741, 52428800000000) if order == 11 else Q(431, 640))
    )
    cost = [sum((2 * l + 1) * mu[l] * h0[l] * f[l, 0][i] for l in mu) for i in range(n)]
    body = [sum(b[l // 2] * f[l, 0][i] for l in mu) for i in range(n)]
    require(z[0] == 0 and cost[0] == 0 and min(z[1:]) > 0)
    require(all(x >= c * y for x, y in zip(cost, z)))
    # Verify the oriented row inequalities directly, multiplying each column before adding.
    U = 10**28
    wt = [int(v * U) for u, v in w]
    for i, row in enumerate(table):
        paid = Q(0)
        for l in range(n):
            close = max(0, Q(row[0][0][l], S) - rho * c * h[i] * h[l] / 2)
            z0 = sum(max(0, v[l]) for m in row for v in m[1:K]) * 2
            z0 += sum(max(0, m[K][l]) for m in row) + max(0, row[1][0][l])
            paid += Q(wt[l], U) * (close + Q(z0, S))
        require(
            all(paid + x * body[i] <= rho * (cost[i] - c * zh[i]) for x in s),
            ("cost", i),
        )
    D = 10**30
    C, T = cosine(K)
    coeff = [j * (P - order + 1 - j) for j in range(1, P - order + 1)]
    require(len(coeff) == P - order)
    # Ascending and descending angular coefficients can be paired by reflection.
    W = sum(k * k for k in coeff)
    invpow = [
        Q(W, sum(x * y for x, y in zip(coeff[m:], coeff))) ** 2
        for m in range(order + 1)
    ]
    diag = [(Q(199, 200) - rho) * c / 4] + [
        (Q(199, 200) - rho) * cost[i] / (2 * w[i][1]) for i in range(1, n)
    ]
    results = []
    for m in range(K + 1):
        v = [(1 if j in (0, K) else 2) * C[m * j % P] for j in range(K + 1)]
        B = [[[0] * n for _ in range(n)] for _ in range(2)]
        error = [0] * n
        den = 2 * S * T
        for i in range(n):
            for j in range(i + 1):
                p = r = herr = 0
                for k, x in enumerate(v):
                    e = table[i][0][k][j] + table[j][0][k][i]
                    y = table[i][1][k][j] + table[j][1][k][i]
                    p += (e + y) * x
                    r += (e - y) * x
                    herr += 4 * (abs(e) + abs(y))
                for q, u in enumerate([p, r]):
                    B[q][i][j] = B[q][j][i] = D * u // den
                err = 2 + herr * D // den
                error[i] += err
                if i != j:
                    error[j] += err
        correction = []
        if m <= order:
            for l in mu:
                if m <= l:
                    weight = (2 * l + 1) * mu[l]
                    for d in range(l + 1 - m, l + 1 + m):
                        weight /= d
                    correction.append((f[l, m], weight * invpow[m]))
        for p, sgn in enumerate([1, -1]):
            A = B[p]
            for i in range(n):
                A[i][i] += int(D * diag[i]) - error[i]
            if m <= order:
                extra = []
                if m == 0 and p == 0:
                    # Polarization for z b^T + b z^T
                    extra.extend(
                        [
                            (plus(z, body), invpow[m] / 2),
                            (plus(z, scale(-1, body)), -invpow[m] / 2),
                        ]
                    )
                if m == 3:
                    extra.append((f[3], -sgn * h3 * invpow[3]))
                if m == 5 and order >= 5:
                    extra.append((f[5], sgn * h5 * invpow[5]))
                if m == 1:
                    extra.append((f[1, 1], sgn * Q(3, 2) * tilt * invpow[1]))
                for vec, coeff0 in [
                    (vec, -sgn * coef) for vec, coef in correction
                ] + extra:
                    q = lcm(*(v.denominator for v in vec))
                    u = [int(q * v) for v in vec]
                    div = q * q * coeff0.denominator
                    for i, row in enumerate(A):
                        h1 = D * coeff0.numerator * u[i]
                        for j in range(n):
                            row[j] += h1 * u[j] // div
                        row[i] -= n
            results.append(gram(A, D))
        if verbose and (m % 10 == 0 or m == K):
            print("frequency", m, "gram checks", len(results), flush=True)
    print(
        "Independent pass",
        n,
        "controls,",
        len(results),
        "Gram tests, minimum integer surplus",
        min(results),
        flush=True,
    )


if __name__ == "__main__":
    t0 = time.monotonic()
    check_data(Path(sys.argv[1]), "-v" in sys.argv)
    print("Seconds %.2f" % (time.monotonic() - t0))
