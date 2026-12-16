#!/usr/bin/env python3
"""Test response templates on one side against arbitrary opposite responses."""

from degree9 import add, sub, scale, mul, sqrtint, PI, U, ZERO, ONE, need, trigs
from fractions import Fraction as F
from math import factorial as fac, comb, isqrt
from array import array
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import tempfile
import sys
import json
import subprocess
import os

ROOT = Path(__file__).resolve().parent
L = (1, 3, 5, 7, 9, 11)
A = (100000000, -67987023, 49052272, -25632610, 9223060, -1777802)
R = 1 << 40


def scale_f(x, c):
    return scale(x, c.numerator, c.denominator)


def divup(a, b):
    return -(-a // b)


def near(x, s):
    a = (x[0] + x[1]) * s // (2 * U)
    if (x[0] + x[1]) * s - 2 * U * a >= U:
        a += 1
    need(
        (a - 1) * U <= x[0] * s <= x[1] * s <= (a + 1) * U,
        "insufficient angle precision",
    )
    return a


@lru_cache(None)
def vertical(l, m):
    # G_lm(theta) = sin(theta)^(m+1) P_l^(m)(cos theta)
    # uses sines for even m, cosines for odd m.
    out = defaultdict(F)
    for i in range((l - m) // 2 + 1):
        d = l - 2 * i - m
        c = F(
            (-1) ** (i + (m + 1) // 2) * fac(2 * l - 2 * i),
            2 ** (l + d + m + 1) * fac(i) * fac(l - i) * fac(d),
        )
        for a in range(m + 2):
            for b in range(d + 1):
                r = m + 1 + d - 2 * (a + b)
                if r >= 0:
                    out[r] += (
                        c * (-1) ** a * comb(m + 1, a) * comb(d, b) * (2 if r else 1)
                    )
    need(m % 2 or out[0] == 0)
    return {r: c for r, c in out.items() if c}


def angles_for_height(j, H):
    z = scale(ONE, j, H)
    # Enclose asin by the Taylor recurrence and a geometric remainder.
    v = t = z
    for k in range(640):
        v = scale(v, j * j * (2 * k + 1) ** 2, H * H * (2 * k + 2) * (2 * k + 3))
        t = add(t, v)
        if v[1] <= 2:
            break
    need(8 * j <= 7 * H)
    t = add(t, (0, divup(v[1] * 49, 15)))
    angle = sub(scale(PI, 1, 2), t)
    co = [ONE, z]
    si = [ZERO, sqrtint(sub(ONE, mul(z, z)))]
    for k in range(2, 13):
        for s in [co, si]:
            s.append(sub(scale(s[-1], 2 * j, H), s[-2]))
    return angle, co, si


def radial(l, m, angles):
    # Primitive to acos(z) minus half the primitive to pi.
    ans = []
    for a, co, si in angles:
        p = ZERO
        for k, c in vertical(l, m).items():
            if not k:
                v = sub(a, scale(PI, 1, 2))
            elif m % 2:
                v = scale(si[k], 1, k)
            else:
                v = scale(sub(ONE, co[k]), 1, k)
            p = add(p, scale_f(v, c))
        ans.append(p)
    return ans


def matrix_set(H, h):
    from degree9 import longitude

    n = len(h[0])
    need(type(H) == int and H >= 2 and H <= 4096 and H & (H - 1) == 0)
    need(n <= 4096 and all(len(r) == n for r in h))
    need(all(type(x) == int and 8 * abs(x) <= 7 * 4096 * H for r in h for x in r))
    J = max((abs(x) + 4095) // 4096 for r in h for x in r) + 1
    trig = trigs(n)
    angles = [angles_for_height(j, H) for j in range(J)]
    C = [[[ZERO] * 13 for _ in range(23)] for _ in h]
    for m in range(12):
        y = longitude(m, n, *trig)
        fixed = []
        for l, lam in zip(L, A):
            if l < m:
                continue
            factor = F(
                lam * (2 * l + 1) * (2 if m else 1) * fac(l - m), 100000000 * fac(l + m)
            )
            coeff = [
                (k // 2 + (0 if m % 2 else 6), factor * c)
                for k, c in vertical(l, m).items()
            ]
            fixed.append((radial(l, m, angles), coeff))
        for i, row in enumerate(h):
            for b in range(1 + (m > 0)):
                # Collect Fourier weights sharing an absolute height.
                lo = [0] * J
                hi = [0] * J
                for v, p in zip(row, y):
                    u, w = p[b]
                    if m % 2 and v < 0:
                        u, w = -w, -u
                    j, r = divmod(abs(v), 4096)
                    lo[j] += (4096 - r) * u
                    hi[j] += (4096 - r) * w
                    if r:
                        lo[j + 1] += r * u
                        hi[j + 1] += r * w
                ids = [(j, (u, w)) for j, (u, w) in enumerate(zip(lo, hi)) if u or w]
                line = C[i][m + 11 * b]
                for values, coeff in fixed:
                    l = r = 0
                    for j, t in ids:
                        x, y1 = mul(values[j], t)
                        l += x
                        r += y1
                    integral = scale((l, r), 1, 4096)
                    for k, c in coeff:
                        line[k] = add(line[k], scale_f(integral, c))
        if m % 4 == 0:
            print("harmonic order", m, flush=True)
    return [[[near(x, R) for x in r] for r in A0] for A0 in C]


def grid(N, C, exe):
    cos, sin = trigs(N)
    X = array(
        "q",
        (
            near(v, 1 << 32)
            for i in range(N)
            for v in [cos(m * i) for m in range(12)]
            + [sin(m * i) for m in range(1, 12)]
        ),
    )
    Y = array(
        "i",
        (
            near((cos if k <= 6 else sin)(2 * (k if k <= 6 else k - 6) * j), 1 << 27)
            for k in range(13)
            for j in range(N)
        ),
    )
    Z = array("q", (v for m in C for row in m for v in row))
    need(sys.byteorder == "little" and X.itemsize == 8 and Y.itemsize == 4)
    inp = array("i", [N, len(C)]).tobytes() + X.tobytes() + Y.tobytes() + Z.tobytes()
    buf = subprocess.run(
        [str(exe)], input=inp, stdout=subprocess.PIPE, check=True
    ).stdout
    need(len(buf) == 16 * len(C))
    return [
        int.from_bytes(buf[j : j + 16], "little", signed=True)
        for j in range(0, len(buf), 16)
    ]


def bound(x, N, C):
    # The two trigonometric bases are orthogonal under uniform angle.
    dth = dph = 0
    for i, row in enumerate(C):
        m = i if i <= 11 else i - 11
        for j, v in enumerate(row):
            k = 2 * (j if j <= 6 else j - 6)
            need(v == 0 or ((m % 2) == (j <= 6)))
            q = v * v * (1 + (m == 0)) * (1 + (k == 0))
            dth += q * k**4
            dph += q * m**4
    l1 = F(sum(abs(x) for r in C for x in r), R)
    p = F(PI[1], U)
    ev = F(23 * 13, R)
    er = l1 / F(2**32) + F(13, 1 << 30)
    rnd = er + (er + l1) / F(2**27)
    tr = p * p * (isqrt(dth) + isqrt(dph) + 2) / F(16 * N * N * R)
    return p / 2 * (F(x, N * N * (1 << 57)) + ev + rnd + tr)


def verify(H, h, N, exe):
    C = matrix_set(H, h)
    vals = grid(N, C, exe)
    a = [bound(x, N, c) for x, c in zip(vals, C)]
    b = max(a)
    print(
        "directions",
        N,
        "responses",
        len(a),
        "argmax",
        a.index(b),
        "uniform upper x 10^12",
        divup(b.numerator * 10**12, b.denominator),
        flush=True,
    )
    return b, C


def build(exe):
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            str(ROOT / "grid.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )


if __name__ == "__main__":
    fd, name = tempfile.mkstemp(prefix="angular-")
    os.close(fd)
    try:
        build(name)
        for f in [ROOT / "precursors.json", ROOT / "profiles.json"]:
            blob = f.read_bytes()
            print(f.name, sha256(blob).hexdigest(), flush=True)
            m = json.loads(blob)
            if f.name == "precursors.json":
                need(
                    len(m["heights"]) == 92
                    and m["H"] == 128
                    and len(m["heights"][0][0]) == 512
                )
            need(all(len(t) == 2 for t in m["heights"]))
            obj = [r for t in m["heights"] for r in t]
            b, C = verify(m["H"], obj, 2048, name)
            need(b < F("0.691990"), "template bound not reached")
    finally:
        Path(name).unlink(missing_ok=True)
