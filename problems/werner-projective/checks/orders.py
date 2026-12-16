#!/usr/bin/env python3
"""A second integer projection and an independently bounded polynomial filter."""

from hashlib import sha256
import argparse
import json
import os
import sys
import subprocess
import tempfile
from array import array
from math import comb, isqrt
from fractions import Fraction as F
from pathlib import Path
from degree9 import trigs, INVPI, U, mul, need
from square import multipliers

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
    need(len(raw) == len(w) * K * 16 and all(type(v) is int and v > 0 for v in w))
    return [
        [
            int.from_bytes(raw[t : t + 16], byteorder="little", signed=True)
            for t in range(j, j + 16 * K, 16)
        ]
        for j in range(0, len(raw), 16 * K)
    ]


def value(table, w):
    K = len(table[0])
    coeff = [sum(a * b for a, b in zip(c, w)) for c in zip(*table)]
    norm = sum(w) * S**2
    filt = multipliers(K)
    top = F(coeff[0] * filt[0][0], norm * filt[0][2])
    need(coeff[0] > 0)
    rest = sum(
        F(abs(x) * max(abs(l), abs(r)), norm * d)
        for x, (l, r, d) in zip(coeff[1:], filt[1:])
    )
    delta = F(K, 2**40)
    error = delta * (2 + delta)
    return top - rest - error, (top - error) / (1 + F(9, 5) * (rest + error))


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


def main(data, reference=None, table=None):
    fd, name = tempfile.mkstemp(prefix="orders-")
    os.close(fd)
    try:
        build(name)
        t = run(name, data)
        if table:
            with table.open("x") as f:
                json.dump(t, f, separators=(",", ":"))
        if reference:
            ref = json.loads(reference.read_text())
            K = data["K"]
            need(len(t) == len(ref) and all(len(r) == K for r in ref))
            delta = F(K, 1 << 40)
            worst = max(
                sum(abs(x - 64 * y) for x, y in zip(r, s)) for r, s in zip(t, ref)
            )
            print(
                "Maximum profile L1 difference, rounded up in units of 10^-17",
                -(-worst * 10**17 // (S * S)),
            )
            need(F(worst, S * S) <= 2 * delta * (2 + delta), "projection mismatch")
        return value(t, data["weights"])
    finally:
        Path(name).unlink(missing_ok=True)


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument(
        "--compare",
        type=Path,
        help="compare every profile with the output of check.py --table",
    )
    arg.add_argument(
        "--table", type=Path, help="write the second cross table to a new file"
    )
    args = arg.parse_args()
    blob = (ROOT / "profiles.json").read_bytes()
    print("profiles.json", sha256(blob).hexdigest(), flush=True)
    v, u = main(json.loads(blob), args.compare, args.table)
    print(
        "Lower bounds on visibility and Gaussian law in units of 10^-17",
        int(v * 10**17),
        int(u * 10**17),
        flush=True,
    )
    need(
        v > F("0.691985193865")
        and u > F("0.691985180778")
        and 1 / v < F("1.445117625155")
    )
