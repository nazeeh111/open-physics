#!/usr/bin/env python3
"""Order-by-order projection and exact multipliers from Spherical sign tests."""

import os
import subprocess
import sys
from array import array
from math import isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = 1 << 100
S = 1 << 47
R = 1 << 192


def require(ok, msg="invalid input"):
    if not ok:
        raise ValueError(msg)


def pi_scaled():
    def atan(n):
        return sum(
            (-1) ** j * (R // ((2 * j + 1) * n ** (2 * j + 1))) for j in range(100)
        )

    return 16 * atan(5) - 4 * atan(239)


def angles(N, L):
    # Cosines at multiples of pi/(2N). Use the first-quadrant signs.
    seq = [R, 0]
    while len(seq) - 1 < N:
        # odd angles in the refined first quadrant from the full half circle
        half = seq + [-x for x in seq[-2::-1]]
        odds = [isqrt((R + x) * R // 2) for x in half[1::2]]
        seq = [x for a in zip(seq[:-1], odds) for x in a] + [0]
    half = seq + [-x for x in seq[-2:0:-1]]
    cos = half + [-x for x in half]
    require(len(cos) == 4 * N)
    pi = pi_scaled()
    sinc = [S] + [
        (cos[(3 * N + m) % (4 * N)] * 2 * N * S) // (pi * m) for m in range(1, L + 1)
    ]
    return [x * S // R for x in cos], sinc


def asin_scaled(j, H):
    # At j/H <= 7/8 the remaining powers are bounded by a geometric series.
    t = s = j * R // H
    for k in range(640):
        t = t * j * j * (2 * k + 1) ** 2 // (H * H * (2 * k + 2) * (2 * k + 3))
        s += t
        if not t:
            break
    return s


def pack(a):
    return b"".join(n.to_bytes(16, "little", signed=True) for n in a)


def meridians(L, H, J):
    # Remove the constant integral at height 0 for odd orders m.
    # p*2**(-e) represents (1-z*z)**(m/2) in units 1/R.
    rt = [isqrt((H * H - j * j) * R**2 // (H * H)) for j in range(J)]
    p = [R] * J
    e = [0] * J
    integ = [[R - j * R // H for j in range(J)], [-asin_scaled(j, H) for j in range(J)]]
    c = R
    for m in range(L + 1):
        if m:
            c = c * isqrt((2 * m + 1) * R**2 // (2 * m)) // R
        out = []
        row = integ[m % 2]
        for j in range(J):
            if m:
                p[j] = p[j] * rt[j] // R
                while p[j] < R:
                    p[j] *= 2
                    e[j] += 1
                require(R <= p[j] < 2 * R)
                row[j] = (m * row[j] - j * (p[j] >> e[j]) // H) // (m + 1)
            out.extend(
                [c * p[j] >> (2 * 192 - 100), c * row[j] >> (2 * 192 - 100), e[j]]
            )
        yield pack(out)
        out = []
        for n in range(m + 1, L + 1):
            a = isqrt((4 * n * n - 1) * D**2 // (n * n - m * m))
            b = isqrt(
                ((n - 1) ** 2 - m * m)
                * (2 * n + 1)
                * D**2
                // ((2 * n - 3) * (n * n - m * m))
            )
            out.extend((a, b))
        yield pack(out)


def inputs(f, H, K, h):
    B = len(h)
    N = len(h[0][0])
    require(all(type(t) is int for pair in h for side in pair for t in side))
    J = (max(abs(t) for pair in h for side in pair for t in side) + 4095) // 4096 + 1
    require(1 <= K <= 2048 and 1 <= B <= 1024)
    require(2 <= H <= 4096 and H & (H - 1) == 0 and (J - 1) * 8 <= 7 * H)
    require(8 <= N <= 4096 and N & (N - 1) == 0)
    require(all(len(a) == 2 and all(len(row) == N for row in a) for a in h))
    require(
        sys.byteorder == "little"
        and array("i").itemsize == 4
        and array("q").itemsize == 8
    )
    for typ, a in [("i", [B, N, H, K, J]), ("i", [x for p in h for r in p for x in r])]:
        array(typ, a).tofile(f)
    for v in angles(N, 2 * K - 1):
        array("q", v).tofile(f)
    for x in meridians(2 * K - 1, H, J):
        f.write(x)


def moments(exe, H, K, h):
    with subprocess.Popen(
        [str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as child:
        try:
            inputs(child.stdin, H, K, h)
        finally:
            child.stdin.close()
        buf = child.stdout.read()
        require(child.wait() == 0, "integer calculation failed")
    require(len(buf) == 32 * K * len(h), "incomplete output")
    ns = [
        int.from_bytes(buf[i : i + 16], "little", signed=True)
        for i in range(0, len(buf), 16)
    ]
    return [
        list(zip(ns[i : i + 2 * K : 2], ns[i + 1 : i + 2 * K : 2]))
        for i in range(0, len(ns), 2 * K)
    ]


def build(exe):
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++20",
            "-O3",
            str(HERE / "moments.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )


def filter_scores(K):
    """Exact odd moments of B squared, in a common integer scale."""
    R = 1 << 108
    d = (K + 1) ** 2
    u = (j * (j + 1) for j in range(K + 1))
    x = [
        R * (d - v) * (200 * d * d - 89 * d * v + 14 * v * v) // (200 * d * d * d)
        for v in u
    ]
    p = [0] * K
    C = lcm(*range(1, 4 * K + 2))
    q = [C * h * (2 * j + 1) for j, h in enumerate(x)]
    den = sum(t * u for t, u in zip(q, x))
    out = []
    for i in range(1, 2 * K):
        row = []
        q = q + [0, 0]
        p = p + [0, 0]
        jmax = min(i + K, 3 * K - i - 1)
        for j in range(jmax + 1):
            a = 2 * j - 1
            b = 2 * j + 3
            # At j=0 the first term has zero prefactor.
            num = (2 * i - 1) * (j * b * q[j - 1] + (j + 1) * a * q[j + 1]) - (
                i - 1
            ) * a * b * p[j]
            y, rem = divmod(num, i * a * b)
            require(rem == 0, "inexact Legendre division")
            row.append(y)
        p, q = q[:-2], row
        if i % 2:
            out.append(sum(a * b for a, b in zip(x, row)))
    require(den > 0 and all(abs(y) <= den for y in out))
    return den, out
