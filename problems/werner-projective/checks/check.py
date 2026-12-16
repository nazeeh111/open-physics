#!/usr/bin/env python3
"""Reproduce a spherical sign certificate. Only Python integers and C++20."""

import argparse
import json
import os
import subprocess
import sys
import tempfile
from array import array
from fractions import Fraction
from math import isqrt, lcm
from hashlib import sha256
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


def assemble(table, weights, filter_data=None):
    K = len(table[0])
    require(len(table) == len(weights) and min(weights) > 0)
    require(
        all(type(x) is int for x in weights) and all(len(row) == K for row in table)
    )
    den = sum(weights) * S**2
    z = [sum(w * c for w, (c, e) in zip(weights, row)) for row in zip(*table)]
    energy = sum(w * sum(e for c, e in row) for w, row in zip(weights, table))
    e = Fraction(energy, 2 * den)
    error = Fraction(K, 2**40)
    tau = 2 * error + error * error
    require(z[0] > 0 and 0 <= e <= 1 + tau)
    total, d = filter_scores(K) if filter_data is None else filter_data
    require(len(d) == K)
    first = Fraction(z[0] * d[0], den * total)
    finite = Fraction(sum(abs(a * b) for a, b in zip(z[1:], d[1:])), den * total)
    return first, finite, tau


def fmt(x, up=False, digits=17):
    # Outward decimal display only. Decisions below use the fractions.
    q = 10**digits
    y = -(-x * q // 1) if up else x * q // 1
    return f"{y // q}.{y % q:0{digits}d}"


def compute(exe, data):
    w = data["weights"]
    H = data["H"]
    K = data["K"]
    h = data["heights"]
    require(type(H) is int and type(K) is int and len(w) == len(h))
    table = moments(exe, H, K, h)
    a, b, d = assemble(table, w)
    print(
        f"{len(w)} profiles, {len(h[0][0]) * 2} sectors, degrees through {2 * K - 1}, squared filter of degree {2 * K}"
    )
    print("first >=", fmt(a), "finite <=", fmt(b, True), "error <=", fmt(d, True))
    v = a - b - d
    direct = (a - d) / (1 + Fraction(9, 5) * (b + d))
    require(v > 0 and direct > 0, "nonpositive bound")
    print("visibility >=", fmt(v), "K_G(3) <=", fmt(1 / v, True))
    print("Gaussian model >=", fmt(direct))
    return v, direct, table


def small_test(exe):
    d, x = filter_scores(1)
    r = 1 << 108
    t = r * (4 - 2) * (200 * 4 * 4 - 89 * 4 * 2 + 14 * 2 * 2) // (200 * 4**3)
    require(Fraction(x[0], d) == Fraction(2 * r * t, r * r + 3 * t * t), "bad filter")
    # Height +/- 1/2 on one half-circle, extended antipodally.
    h = [[[4096] * 8, [-4096] * 8], [[0] * 8, [0] * 8], [[2048] * 8, [-2048] * 8]]
    x = moments(exe, 2, 1, h)
    # The degree-one azimuthal part has length proportional to the
    # integral of sqrt(1-z^2) from 0 to 1/2, equal to sqrt(3)/8+pi/12.
    a = Fraction(27, 64)
    b = Fraction(143716277012404, 10**15)
    c = Fraction(3, 4) * Fraction(7, 8) ** 2
    tau = Fraction(2, 1 << 40) + Fraction(1, 1 << 80)
    for ((z, t),), expected in zip(
        x,
        [
            (b, 2 * a - b),
            (Fraction(3, 4), Fraction(3, 4)),
            (c - (a - b) / 4, c + (a - b) / 4),
        ],
    ):
        require(abs(Fraction(z, S * S) - expected[0]) < tau, "degree-one cross check")
        require(
            abs(Fraction(t, 2 * S * S) - expected[1]) < tau, "degree-one energy check"
        )


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument(
        "--test-only", action="store_true", help="run the small exact checks only"
    )
    arg.add_argument(
        "--table",
        type=Path,
        help="write computed cross products to a new file for orders.py",
    )
    args = arg.parse_args()
    fd, tmp = tempfile.mkstemp(prefix="werner-")
    os.close(fd)
    run = Path(tmp)
    try:
        build(run)
        small_test(run)
        print("Sign, interpolation and filter checks passed.", flush=True)
        if not args.test_only:
            blob = (HERE / "profiles.json").read_bytes()
            print("profiles.json", sha256(blob).hexdigest(), flush=True)
            result, model, table = compute(run, json.loads(blob))
            if args.table:
                with args.table.open("x") as file:
                    json.dump(
                        [[c for c, e in row] for row in table],
                        file,
                        separators=(",", ":"),
                    )
            require(result > Fraction("0.691985193865"), "claimed margin was missed")
            require(model > Fraction("0.691985180778"), "Gaussian model comparison")
            require(
                Fraction(1, result) < Fraction("1.445117625155"),
                "upper bound comparison",
            )
    finally:
        run.unlink(missing_ok=True)
