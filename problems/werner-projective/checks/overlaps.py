#!/usr/bin/env python3
"""Check the overlap obstruction using the integers in overlaps.json."""

from fractions import Fraction as F
from pathlib import Path
from array import array
from math import comb
from hashlib import sha256
import sys, os, json, tempfile, subprocess
from check import moments, build, S
from degree9 import trigs, U, need
from check import filter_scores

ROOT = Path(__file__).resolve().parent
R = 1 << 42
W = 1 << 46
T = 1 << 32
V = F(173, 250)


def waves(K):
    # P_(2n+1)(sin t)/sin t in the basis cos(2jt), 0<=j<=n.
    # Common denominator 4**(2K-1).
    c = [comb(2 * j, j) for j in range(2 * K)]
    rows = []
    for n in range(K):
        b = [0] * K
        tail = 0
        for j in range(n, -1, -1):
            h = 4 * c[n - j] * c[n + j + 1] - tail
            if j == 0:
                need(h % 2 == 0)
                h //= 2
            b[j] = (-1) ** j * h * 4 ** (2 * (K - 1 - n))
            tail = h
        need(sum((-1) ** i * v for i, v in enumerate(b)) == 4 ** (2 * K - 1))
        rows.append(b)
    return rows


def differentiated(row):
    # derivative in x=sin^2 t.  cos(2jt)=T_j(1-2x).
    b = [0] * len(row)
    sums = [0, 0]
    for i in reversed(range(len(row))):
        b[i] = -(4 if i else 2) * sums[(i + 1) % 2]
        sums[i % 2] += i * row[i]
    return b


def weights(table, K, n, den, f, scale):
    rows = waves(K)
    base = den * scale**2 * 4 ** (2 * K - 1)
    for z in table:
        a = [0] * K
        for j, u in enumerate(z):
            c = u * f[j]
            for k in range(j + 1):
                a[k] += c * rows[j][k]
        fac = base
        for i in range(n):
            if i:
                fac *= i * 128
                a = differentiated(a)
            yield from (v * R // fac for v in a)


def mesh(d):
    cos, _ = trigs(d)
    for j in range(2 * d):
        l, u = cos(j)
        a = (l + u) * W // (2 * U)
        need((a - 2) * U <= l * W <= u * W <= (a + 2) * U)
        yield a


def records(tree, values):
    need(isinstance(tree, list) and len(tree) > 0)
    code = tree[0]
    need(type(code) is int and 0 <= code <= 8)
    values.append(code)
    if code:
        for r in tree[1:]:
            need(len(r) % 2 == 0 and all(type(t) is int for t in r))
            values.append(len(r) // 2)
            values.extend(r)
    else:
        for child in tree[1:]:
            records(child, values)


def run(data):
    K, H, d = data["K"], data["H"], data["grid"]
    need((K, H, d) == (128, 128, 1024))
    h = [[[4096 * t for t in r] for r in pair] for pair in data["heights"]]
    need(1 <= len(h) <= 1024 and len(h[0][0]) == 256)
    need(sys.byteorder == "little" and array("q").itemsize == 8)
    e = F(K, 1 << 40)
    bound = V * (1 + F(9, 5) * e * (2 + e))
    goal = 185757336 * 16
    need(bound < F(goal, T))
    print("Threshold", goal, "in units of 2^-32", flush=True)
    fd, name = tempfile.mkstemp(prefix="overlaps-")
    os.close(fd)
    try:
        build(name)
        table = [[c for c, _ in row] for row in moments(name, H, K, h)]
        print("Projections complete", len(h), "pairs", flush=True)
        den, f = filter_scores(K)
        values = array("q", [len(h), goal])
        values.extend(mesh(d))
        values.extend(weights(table, K, 3, den, f, S))
        need(len(data["proof"]) == 2)
        for tree in data["proof"]:
            records(tree, values)
        subprocess.run(
            [
                os.getenv("CXX", "c++"),
                "-std=c++20",
                "-O3",
                str(ROOT / "overlaps.cpp"),
                "-o",
                name,
            ],
            check=True,
        )
        subprocess.run([name], input=values.tobytes(), check=True)
        print("Five-magnitude comparison passed given the four disjoint interval laws.")
    finally:
        Path(name).unlink(missing_ok=True)


if __name__ == "__main__":
    blob = (ROOT / "overlaps.json").read_bytes()
    print("overlaps.json", sha256(blob).hexdigest(), flush=True)
    run(json.loads(blob))
