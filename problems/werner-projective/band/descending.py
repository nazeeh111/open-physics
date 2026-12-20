"""Projection by descending order, with energy. Adapted from the spherical sign tests."""

import os
import subprocess
import sys
from array import array
from math import comb, isqrt
from pathlib import Path

from trig import INVPI, U, mul, need, trigs

ROOT = Path(__file__).resolve().parent
D = 1 << 102
P = 1 << 76
R = 1 << 172
S = 1 << 50


def arcsin(j, H):
    # 2 atan(z/(1+sqrt(1-z^2))) by the alternating series.
    v = isqrt((H * H - j * j) * R * R // (H * H))
    w = j * R * R // (H * (R + v))
    need(5 * w <= 3 * R)
    a = 0
    for k in reversed(range(180)):
        a = R // (2 * k + 1) - a * w * w // (R * R)
    return 2 * w * a // R


def diagonals(K, H, J):
    h = [H * H - j * j for j in range(J)]
    y = h.copy()
    x = [-arcsin(j, H) for j in range(J)]
    bits = H.bit_length() - 1
    for n in range(1, K * 2, 2):
        a = (2 * n + 1) * comb(2 * n, n)
        kappa = isqrt((a * R * R) >> (2 * n))
        bn = bits * n
        row = []
        for j, v in enumerate(y):
            # The positive square root is taken after extracting an
            # even power of two. Both the shift and the root floor exactly.
            k = (v.bit_length() - 1) // 2
            e = bn - k
            t = 2 * (k - 172)
            mantissa = isqrt(v >> t if t >= 0 else v << -t)
            need(R <= mantissa < 2 * R and e >= 0)
            q = (kappa * mantissa * D) // (R * R)
            rn = mantissa >> e
            x[j] = (n * x[j] * H - j * rn) // (H * (n + 1))
            row.extend([q, x[j] * kappa * D // (R * R), e])
            y[j] *= h[j] * h[j]
        yield row


def params(m, K):
    v = []
    for n in range(2 * (m // 2) + 1, 2 * K, 2):
        c = (n + m) * (n - m + 1)
        v.extend(
            [isqrt(4 * m * m * D * D // c), isqrt((n - m) * (n + m + 1) * D * D // c)]
        )
    return v


def stream(f, data):
    K = data["K"]
    H = data["H"]
    h = data["heights"]
    B = len(h)
    N = len(h[0][0])
    need(
        1 <= K <= 2048 and 1 <= B <= 1024 and H >= 2 and H <= 4096 and H & (H - 1) == 0
    )
    need(8 <= N <= 4096 and N & (N - 1) == 0 and len(data["weights"]) == B)
    need(all(len(t) == 2 and all(len(r) == N for r in t) for t in h))
    z = [a for t in h for r in t for a in r]
    need(all(type(a) is int for a in z))
    J = 1 + (max(map(abs, z)) + 4095) // 4096
    need(
        8 * (J - 1) <= 7 * H and sys.byteorder == "little" and array("i").itemsize == 4
    )
    array("i", [K, H, B, N, J] + z).tofile(f)

    def put(r):
        f.write(b"".join(v.to_bytes(16, "little", signed=True) for v in r))

    _, sn = trigs(N)

    def sine(j):
        lo, hi = mul(sn(j), INVPI)
        y = (lo + hi) * P // (2 * U)
        need((y - 2) * U <= lo * P <= hi * P <= (y + 2) * U)
        return y

    put(map(sine, range(2 * N)))
    put(isqrt(j * j * D * D // (H * H - j * j)) for j in range(J))
    put(isqrt((H * H - j * j) * D * D // (H * H)) for j in range(J))
    for d in diagonals(K, H, J):
        put(d)
    for m in range(2 * K - 1, 0, -1):
        put(params(m, K))


def run(exe, data):
    with subprocess.Popen(
        [str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as child:
        try:
            stream(child.stdin, data)
        finally:
            child.stdin.close()
        raw = child.stdout.read()
        need(child.wait() == 0)
    K = data["K"]
    w = data["weights"]
    need(len(raw) == len(w) * K * 32 and all(type(v) is int and v > 0 for v in w))

    def pair(j):
        return tuple(
            int.from_bytes(raw[t : t + 16], byteorder="little", signed=True)
            for t in (j, j + 16)
        )

    return [
        [pair(t) for t in range(j, j + 32 * K, 32)] for j in range(0, len(raw), 32 * K)
    ]


def build(name):
    subprocess.run(
        [
            os.getenv("CXX", "c++"),
            "-O3",
            "-std=c++20",
            str(ROOT / "orders.cpp"),
            "-o",
            str(name),
        ],
        check=True,
    )
