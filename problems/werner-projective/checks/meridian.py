#!/usr/bin/env python3
"""Second one-sided check by powers of dot products and polar primitives."""

import os, sys, json, subprocess, tempfile
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb, isqrt
from functools import lru_cache
from array import array
from cartesian import PI, Q, ONE, Z, INVERSE, diff, product, plus, times
from degree9 import need

ROOT = Path(__file__).resolve().parent
V = 1 << 46
A = 1 << 42
D = 32768
M = 2048


def near(x, q):
    a = (x[0] + x[1]) * q // (2 * Q)
    need((a - 2) * Q <= x[0] * q <= x[1] * q <= (a + 2) * Q)
    return a


def powers(x, n):
    r = [ONE]
    for i in range(n):
        r.append(product(r[-1], x))
    return r


def table(n):
    need(n >= 2 and n & (n - 1) == 0)

    @lru_cache(None)
    def cos(j):
        if j < 0 or j >= 2 * n:
            return cos(j % (2 * n))
        if j > n:
            return cos(2 * n - j)
        if j > n // 2:
            return times(cos(n - j), -1)
        if j == 0:
            return ONE
        if 2 * j == n:
            return Z
        u, v = plus(ONE, cos(2 * j))
        return (isqrt(u * Q // 2), isqrt(v * Q // 2) + 1)

    return cos, lambda j: cos(n // 2 - j)


@lru_cache(None)
def radial(j, H):
    # Integrals of z^(2k) sqrt(1-z^2), 0..j/H
    t = times(ONE, j, H)
    u = times(ONE, H * H - j * j, H * H)
    r = (isqrt(u[0] * Q), isqrt(u[1] * Q) + 1)
    w = (Q * t[0] // (Q + r[1]), -(-Q * t[1] // (Q + r[0])))
    need(w[1] * 5 <= 3 * Q)
    y = Z
    for i in reversed(range(112)):
        y = diff(times(ONE, 1, 2 * i + 1), product(product(w, w), y))
    need(3**225 * Q < 5**225)
    arcs = times(plus(product(w, y), (-1, 1)), 2)
    a = [times(plus(arcs, product(t, r)), 1, 2)]
    p = powers(t, 12)
    for k in range(1, 6):
        a.append(
            times(
                diff(times(a[-1], 2 * k - 1), product(p[2 * k - 1], product(r, u))),
                1,
                2 * k + 2,
            )
        )
    return a, p


def vertical(j, H, n, k):
    a, p = radial(j, H)
    v = Z
    for i in range(k // 2 + 1):
        m = n - k + 2 * i
        h = a[m // 2] if k % 2 else times(diff(ONE, p[m + 1]), 1, m + 1)
        v = plus(v, times(h, comb(k // 2, i) * (-1) ** (i + k % 2)))
    return v


def kernel():
    z = [F(0)] * 12
    for i, num in enumerate(
        [100000000, -67987023, 49052272, -25632610, 9223060, -1777802]
    ):
        n = 2 * i + 1
        for j in range(i + 1):
            z[n - 2 * j] += F(
                num * (2 * n + 1) * (-1) ** j * comb(n, j) * comb(2 * n - 2 * j, n),
                10**8 * 2**n,
            )
    return z


def factors(m, J, H):
    # For each height, form the coefficients at 16 polar angles. Recover
    # the Fourier polynomial by the exact 16-point transform.
    angles = table(16)
    co, sn = angles
    x = [powers(co(i), 12) for i in range(16)]
    y = [powers(sn(i), 12) for i in range(16)]
    rows = [[Z] * 13 for _ in range(J)]
    for n, w in enumerate(kernel()):
        if not w or n < m:
            continue
        for k in range(m, n + 1, 2):
            c = w * F(comb(n, k) * comb(k, (k - m) // 2) * (2 if m else 1), 2**k)
            f = [product(x[i][n - k], y[i][k + 1]) for i in range(16)]
            h = []
            for l in range(13):
                fun = co if l <= 6 else sn
                r = l if l <= 6 else l - 6
                a = Z
                for i in range(16):
                    a = plus(a, product(f[i], fun(2 * r * i)))
                h.append(times(a, c.numerator, c.denominator * (8 if l else 16)))
            for j in range(J):
                v = vertical(j, H, n, k)
                for i, t in enumerate(h):
                    rows[j][i] = plus(rows[j][i], product(t, v))
    return rows


def blocks(h, H):
    n = len(h[0])
    J = 1 + max((abs(t) + 4095) // 4096 for r in h for t in r)
    need(8 * (J - 1) <= 7 * H and n <= 4096 and all(len(r) == n for r in h))
    need(all(type(t) is int for r in h for t in r))
    cs, sn = table(n)
    C = [[[0] * 13 for _ in range(23)] for a in h]
    for m in range(12):
        v = factors(m, J, H)
        for sign, fun in enumerate([sn, cs] if m else [sn]):
            if not m:
                g = [times(ONE, 1, n)] * n
            else:
                g = [
                    times(
                        product(INVERSE, diff(fun((i + 1) * m), fun(i * m))),
                        (-1) ** sign,
                        m,
                    )
                    for i in range(n)
                ]
            for j, r in enumerate(h):
                t = [0] * J
                u = [0] * J
                for a, (l, b) in zip(r, g):
                    if a < 0 and m % 2:
                        l, b = -b, -l
                    k, y = divmod(abs(a), 4096)
                    t[k] += l * (4096 - y)
                    u[k] += b * (4096 - y)
                    if y:
                        t[k + 1] += l * y
                        u[k + 1] += b * y
                z = [Z] * 13
                for k, (i, y) in enumerate(zip(t, u)):
                    if i or y:
                        for p, b in enumerate(v[k]):
                            z[p] = plus(z[p], product((i, y), b))
                C[j][m + 11 * sign] = [near(times(x, 1, 4096), A) for x in z]
        if m % 4 == 0:
            print("Fourier block", m, flush=True)
    return C


def payload(C):
    cs, sn = table(D)
    g = [cs(i) for i in range(2 * D)]
    x = array("q", [len(C)])
    x.extend(near(t, V) for t in g)
    x.extend(near(times(product(t, INVERSE), 1, 2), V) for t in g)
    co, si = table(M)
    x.extend(
        near(t, V)
        for i in range(M)
        for t in [co(i * j) for j in range(12)] + [si(i * j) for j in range(1, 12)]
    )
    x.extend(v for z in C for t in z for v in t)
    need(sys.byteorder == "little" and x.itemsize == 8)
    return x.tobytes()


def upper(C, mass):
    p = F(PI[1], Q)
    a = sum(abs(y) for r in C for y in r)
    err = F(2 * 13 * 23, A) + F(2 * a, A * V) + F(13, 2**32)
    # periodic interpolation in longitude, integrated over theta
    b = sum(
        y * y * (i if i <= 11 else i - 11) ** 4 * (1 + int(j == 0))
        for i, r in enumerate(C)
        for j, y in enumerate(r)
    )
    return (
        p
        / 2
        * (
            F(mass, 60 * V * (1 << 32) * M)
            + err
            + p * p * (isqrt(b) + 1) / (16 * M * M * A)
        )
    )


def verify(exe, h, H):
    C = blocks(h, H)
    v = subprocess.run(
        [exe], input=payload(C), stdout=subprocess.PIPE, check=True
    ).stdout
    need(len(v) == len(h) * 16)
    estimates = [
        upper(c, int.from_bytes(v[16 * i : 16 * (i + 1)], "little", signed=True))
        for i, c in enumerate(C)
    ]
    value = max(estimates)
    print(
        "Responses",
        len(h),
        "upper in units of 10^-12",
        -(-value * 10**12 // 1),
        "index",
        estimates.index(value),
        flush=True,
    )
    need(value < F("0.691990"), "template score too large")


if __name__ == "__main__":
    fd, name = tempfile.mkstemp(prefix="polar-")
    os.close(fd)
    try:
        subprocess.run(
            [
                os.getenv("CXX", "c++"),
                "-std=c++20",
                "-O3",
                str(ROOT / "integral.cpp"),
                "-o",
                name,
            ],
            check=True,
        )
        for f in ["precursors.json", "profiles.json"]:
            raw = (ROOT / f).read_bytes()
            data = json.loads(raw)
            print(f, sha256(raw).hexdigest(), flush=True)
            verify(name, [r for pair in data["heights"] for r in pair], data["H"])
    finally:
        Path(name).unlink(missing_ok=True)
