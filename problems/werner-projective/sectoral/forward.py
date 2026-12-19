"""Integer and rational verification of a weighted angular comparison."""

import gzip
import hashlib
import json
import sys
import time
from array import array
from base64 import b64decode
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, lcm
from pathlib import Path

from geometry import Chart, check

D = 10**28
Z = 10**46


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def load(path):
    meta = json.loads(path.read_text())
    raw = gzip.decompress(b64decode("".join(meta["blocks"]), validate=True))
    check(hashlib.sha256(raw).hexdigest() == meta["sha256"], "data digest")
    x = array("q")
    check(x.itemsize == 8)
    x.frombytes(raw)
    if sys.byteorder != "little":
        x.byteswap()
    return meta, x


@lru_cache(None)
def trig_table(P):
    # cos(2 pi k/P) for k up to P-1. Take the angle in [0,pi].
    def atan(q):
        return sum(
            (-1) ** i * (Z // ((2 * i + 1) * q ** (2 * i + 1))) for i in range(39)
        )

    check(Z < 79 * 5**79)
    # Each sum has error below 40 units. Machin's formula gives <800 units.
    pi = 16 * atan(5) - 4 * atan(239)
    out = []
    for i in range(P):
        x = (pi * 2 * min(i, P - i)) // P
        check(0 <= x <= 4 * Z)
        # Evaluate Taylor terms at exact rational x/Z, floor each separately.
        q = sum(
            (-1) ** j * ((Z * x ** (2 * j)) // (Z ** (2 * j) * factorial(2 * j)))
            for j in range(39)
        )
        check(Z * 4**78 < factorial(78))
        out.append(q)
    # Rounding, tail and argument errors together are below 1000 units.
    return out


def budget(meta, q, L, b, f, rho, c):
    n = q.n
    P = meta["period"]
    k = P // 2 + 1
    s0, s1 = F(0), F(309, 2000) if meta["degree"] == 22 else F(219, 1000)
    check(0 <= s0 <= s1 <= F(1, 2))
    R = meta["scale"]
    # The integral averages use certified upper bounds on each basis weight.
    B = 10**27
    w = [ceil(v * B) for u, v in q.w]
    E = R * B
    smallest = []
    for i in range(n):
        allowed = rho * (f[i] - c * q.zp[i]) - max(b[i] * s0, b[i] * s1)
        check(allowed >= 0, ("negative allowance", i, float(allowed)))
        total = F(0)
        j0 = 2 * n * k * i
        count = 0
        for j in range(n):
            r = L[j0 + j] - rho * c * q.p[i] * q.p[j] * R / 2
            total += max(0, r) * w[j]
            count += max(0, L[j0 + n * k + j]) * w[j]
        for p in (j0, j0 + n * k):
            for u in range(1, k):
                d = p + u * n
                count += (1 if u * 2 == P else 2) * sum(
                    max(0, L[d + j]) * w[j] for j in range(n)
                )
        gap = allowed - (total + count) / E
        check(gap >= 0, ("row", i, float(gap), float(allowed)))
        if i:
            smallest.append(gap)
    return min(smallest)


def circulant(q, P, L):
    n = q.n
    k = P // 2 + 1
    # Store real cosine polynomials of the symmetric part, twice the integer coefficients.
    out = []
    for i in range(n):
        for j in range(i + 1):
            z = []
            for s in range(2):
                ui = ((2 * i + s) * k) * n + j
                uj = ((2 * j + s) * k) * n + i
                z.append(
                    [
                        (1 if d == 0 or d * 2 == P else 2)
                        * (L[ui + d * n] + L[uj + d * n])
                        for d in range(k)
                    ]
                )
            out.append(z)
    return out


def spd(M, message):
    # Each rounded Schur complement is made smaller in positive semidefinite order.
    n = len(M)
    smallest = M[0][0]
    for k in range(n):
        v = M[k][k]
        check(v > 0, (message, "pivot", k, v / D))
        smallest = min(smallest, v)
        for i in range(k + 1, n):
            a = M[i]
            u = a[k]
            for j in range(k + 1, i + 1):
                a[j] -= u * M[j][k] // v
            a[i] -= n - k
    return F(smallest, D)


def outer(M, x, y, w):
    if w == 0:
        return
    s = lcm(*(u.denominator for u in x))
    t = lcm(*(u.denominator for u in y))
    a = [int(z * s) for z in x]
    b = [int(z * t) for z in y]
    v = D * w.numerator
    d = w.denominator * s * t
    for i, r in enumerate(M):
        h = v * a[i]
        for j in range(i + 1):
            r[j] += h * b[j] // d
        # 1 unit per entry covers the row error, including mixed rank-one terms.
        r[i] -= len(M)


@lru_cache(None)
def chart(n, split, taper):
    return Chart(list(map(F, split)), n, taper)


def helm(meta, L, verbose=False):
    n = meta["degree"]
    P = meta["period"]
    R = meta["scale"]
    check((n, P) in [(22, 112), (6, 84)] and R == 10**10)
    order = n // 2
    check(meta["taper"] == 1)
    q = chart(n, tuple(meta["split"]), meta["taper"])
    k = P // 2 + 1
    N = q.n
    check(len(L) == N * N * k * 2, "wrong array size")
    tilt = F(meta["tilt"])
    c, rho, h3, h5 = map(F, [meta[v] for v in ("core", "rho", "h3", "h5")])
    check(0 < c <= 1 and 0 < rho < F(199, 200) and h3 >= 0 and h5 >= 0)
    coeff = list(map(F, meta["affine"]))
    check(len(coeff) == len(q.lam))
    b = q.zonal(coeff)
    f = q.f
    check(all(x >= c * y for x, y in zip(f, q.z)), "radial lower bound")
    mg = budget(meta, q, L, b, f, rho, c)
    print(
        "vertical dimension",
        N,
        "longitude period",
        P,
        "row reserve",
        float(mg),
        flush=True,
    )
    # Reserve matrix financed by (199/200-rho) times the true cost.
    slack = [(F(199, 200) - rho) * c / 4] + [
        (F(199, 200) - rho) * f[i] / (2 * q.w[i][1]) for i in range(1, N)
    ]
    d = P - order - 1
    u = [(r + 1) * (d + 1 - r) for r in range(d + 1)]
    norm = sum(x * x for x in u)
    mu = [F(sum(x * y for x, y in zip(u, u[m:])), norm) for m in range(order + 1)]
    check(mu[0] == 1 and min(mu) > 0)
    tr = trig_table(P)
    co = circulant(q, P, L)
    smallest = []
    for m in range(k):
        cos = [tr[(j * m) % P] for j in range(k)]
        a = [[0] * (i + 1) for i in range(N)]
        e = [[0] * (i + 1) for i in range(N)]
        # entrywise error at most 1/D from each flooring plus the trigonometric errors
        err = [0] * N
        r = 0
        denom = 2 * R * Z
        for i in range(N):
            for j in range(i + 1):
                va, ve = co[r]
                r += 1
                a[i][j] = sum(x * y for x, y in zip(cos, va)) * D // denom
                e[i][j] = sum(x * y for x, y in zip(cos, ve)) * D // denom
                gap = 3 + 1000 * D * (sum(map(abs, va)) + sum(map(abs, ve))) // denom
                err[i] += gap
                if i != j:
                    err[j] += gap
        for sign in [1, -1]:
            M = [[x + sign * y for x, y in zip(p, r)] for p, r in zip(a, e)]
            for i in range(N):
                M[i][i] += floor(slack[i] * D) - err[i]
            if m <= order:
                w = 1 / mu[m] ** 2
                for l, t in zip(q.degrees, q.lam, strict=True):
                    if m <= l:
                        x = q.q[l, m]
                        outer(
                            M,
                            x,
                            x,
                            -w
                            * sign
                            * t
                            * F((2 * l + 1) * factorial(l - m), factorial(l + m)),
                        )
                if m == 0 and sign == 1:
                    outer(M, q.z, b, w)
                    outer(M, b, q.z, w)
                if m == 1:
                    outer(M, q.q[1, 1], q.q[1, 1], w * F(3, 2) * tilt * sign)
                if m == 3:
                    outer(M, q.rad[3], q.rad[3], -sign * h3 * w)
                if m == 5 and order >= 5:
                    outer(M, q.rad[5], q.rad[5], sign * h5 * w)
            smallest.append(spd(M, (m, sign)))
        if verbose and (m < 12 or m % 10 == 0):
            print("mode", m, "least pivot so far", float(min(smallest)), flush=True)
    print(
        "proved",
        2 * k,
        "positive matrices, smallest pivot >",
        max(0, floor(min(smallest) * 10**9) - 1),
        "/ 10^9",
        flush=True,
    )
    return True


if __name__ == "__main__":
    start = time.monotonic()
    meta, L = load(Path(sys.argv[1]))
    helm(meta, L, "-v" in sys.argv)
    print("PASS in %.2f seconds" % (time.monotonic() - start))
