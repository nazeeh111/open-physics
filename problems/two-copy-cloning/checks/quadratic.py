#!/usr/bin/env python3
"""An obstruction to quadratic choices in the fixed-player dual.

The input contains only the lower triangle of the integer Gram matrix.
Python 3.10+ suffices. Every inequality and equality uses exact arithmetic.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
import gzip
import json
import sys

N = 40_000_000
G = range(4)
CHARS = range(8)
SIZE = 500
HASH = "d4c27ac0d3418dde20fc2a3dd1182195ffb4f662d7d6083975dfae5e20a2d68c"


def check(b, name):
    if not b:
        raise ArithmeticError(name)


def chi(i, j):
    return 1 if i == 0 or j == 0 or i == j else -1


def addresses():
    """Position of V_j^T F_d V_k w_i. F_0 is the identity."""
    pos = {}
    for i in G:
        c = 125 * i
        for j, d, k in product(G, CHARS, G):
            if not d and j == k:
                idx = 125 * i
            else:
                c += 1
                idx = c
            pos[i, j, d, k] = idx
        check(c == 125 * i + 124, "index range")
    return pos


def positive(H):
    """Round a triangular factor down and prove diagonal dominance of the rest."""
    unit = 1 << 16
    square = unit * unit
    load = 1000
    L = []
    margin = [0] * len(H)
    for i, row in enumerate(H):
        v = []
        for j, u in enumerate(L):
            target = square * row[j] - sum(map(int.__mul__, v, u))
            d, r = divmod(target, u[-1])
            v.append(d)
            margin[i] -= r
            margin[j] -= r
        target = square * (row[i] - load) - sum(x * x for x in v)
        check(target > 0, ("pivot", i))
        t = isqrt(target)
        v.append(t)
        margin[i] += square * load + target - t * t
        L.append(v)
    check(min(margin) > 0, "positive definite remainder")
    print("Minimum dominance margin", min(margin))


def gram(data):
    check(len(data) == SIZE, "row count")
    for i, row in enumerate(data):
        check(len(row) == i + 1 and all(type(x) is int for x in row), "integer triangle")
        check(row[i] == N, "unit vectors")
    H = [[data[max(i, j)][min(i, j)] for j in range(SIZE)] for i in range(SIZE)]
    positive(H)
    return H


def realization(H, pos):
    basis = list(product(G, CHARS, G))
    for i, d, k in basis:
        for h, f, m in basis:
            a = H[pos[i, 0, d, k]][pos[h, 0, f, m]]
            for j in G:
                check(H[pos[i, j, d, k]][pos[h, j, f, m]] == a,
                      "common column Gram")
            for b in (1, 2, 4):
                check(H[pos[i, 0, d ^ b, k]][pos[h, 0, f ^ b, m]] == a,
                      "Fourier shift")
    for i in G:
        for j in G:
            if i != j:
                check(H[125 * i][125 * j] == 36_109_200, "distinct-vector overlap")


def moments(H, pos):
    # The sum over the two signs vanishes when the total high bit is odd.
    count = 0
    for j, d, k in product(G, CHARS, G):
        for p, f, q in product(G, CHARS, G):
            if (d ^ f) & 4:
                continue
            vals = []
            for i in G:
                a = 0
                for v in G:
                    r = pos[i, j ^ v, d ^ (v if d & 4 else 0), k ^ v]
                    t = pos[i, p ^ v, f ^ (v if f & 4 else 0), q ^ v]
                    a += H[r][t]
                vals.append(a)
            check(len(set(vals)) == 1, ("order-two condition", j, d, k, p, f, q))
            count += 1
    check(count == 8192, "order-two count")
    print("Even pairs", count)


def objective(H, pos):
    # Four times N times the first term, and 128 N times each of the
    # two norm sums and their cross inner product. The first block
    # index of a transported vector is zero for the identity rows.
    r = a = b = c = 0
    for i, j in product(G, repeat=2):
        r += chi(i, j) * H[125 * i][pos[i, j, 4 + j, j]]
    for i, j, k, d in product(G, G, G, CHARS):
        sign = chi(i, d % 4)
        a += sign * H[125 * j][pos[k, 0, d, 0]]
        b += sign * H[125 * i][pos[i, j, d, k]]
        c += sign * H[125 * j][pos[i, 0, d, k]]
    print("Integer sums", r, a, b, c)
    R = Fraction(r, 4 * N)
    A, B, C = (Fraction(y, 128 * N) for y in (a, b, c))
    check((r, a, b, c) == (272961088, 4745783936, 4745783744, 4745684972),
          "four integer sums")
    check(A + B >= 2 * abs(C), "Cauchy comparison")
    print("R, A, B, C", R, A, B, C)

    def value(x):
        return R + 4 * (A + B + 2 * C) / (x - 1) + 4 * (A + B - 2 * C) / (x + 1)

    x = Fraction(261, 50)
    y = Fraction(2601, 500)
    check(value(x) > x, "quadratic obstruction")
    check(value(y) - y > Fraction(1, 30), "separation margin")
    overlap = Fraction(36_109_200, N)
    room = Fraction(23, 40) - (1 - overlap) / 2
    check(room > 0 and room**2 > (1 - overlap) * (1 + 2 * overlap),
          "trace norm comparison")
    check(Fraction(4 * 23, 40 * 69) == Fraction(1, 30), "distance comparison")
    for s in (x, y):
        print("s", s, "test", value(s), "excess", value(s) - s)


def main():
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -IB quadratic.py")
    data = Path(__file__).with_suffix(".json.gz").read_bytes()
    check(sha256(data).hexdigest() == HASH, "certificate digest")
    H = gram(json.loads(gzip.decompress(data)))
    pos = addresses()
    realization(H, pos)
    moments(H, pos)
    objective(H, pos)


if __name__ == "__main__":
    main()
