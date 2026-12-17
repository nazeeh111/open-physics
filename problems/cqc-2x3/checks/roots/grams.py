#!/usr/bin/env python3
"""Verify the qutrit covariance estimate for every nonnegative penalty.

Integer coefficient comparison in the Weyl basis, with exact elimination
of two families of Gram matrices. No numerical eigensolver or optimizer is used.
"""
from collections import defaultdict
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(block, n):
    require(len(block) == n+1, "block size")
    den = block[0]
    require(type(den) is int and den > 0, "denominator")
    matrix = []
    for i, row in enumerate(block[1:]):
        require(len(row) == n-i and all(type(x) is int for x in row), "triangle")
        matrix.append([r[i] for r in matrix] + row)
    return den, matrix


def psd(matrix):
    """Use scaled integer Schur complements and check zero pivots."""
    rank = 0
    while matrix:
        t = matrix[0]
        p = t[0]
        require(p >= 0, "negative pivot")
        if p == 0:
            require(not any(t), "nonzero row at a zero pivot")
            matrix = [r[1:] for r in matrix[1:]]
            continue
        rank += 1
        v = [[p*x - r[0]*y for x, y in zip(r[1:], t[1:])] for r in matrix[1:]]
        g = gcd(*(gcd(*r) for r in v)) or 1
        matrix = [[x//g for x in r] for r in v]
    return rank


ALL = range(9)
COL = (1, 2, 3, 6)
REP = (0, 1, 4)


def join(i, j):
    return (i//3 + j//3) % 3 * 3 + (i+j) % 3


def neg(i):
    return (-1*(i//3)) % 3 * 3 + (-i) % 3


def tr2(*word):
    # Twice the unnormalized trace, in coordinates 1 and i sqrt(3).
    i = h = 0
    for j in word:
        h += 2*((i%3)*(j//3) - (j%3)*(i//3))
        i = join(i, j)
    return ((6, 0), (-3, 3), (-3, -3))[h % 3] if not i else (0, 0)


def times(x, y):
    return x[0]*y[0]-3*x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def coefficients(scale, kind):
    """Both real and imaginary parts of the target, with integer scale."""
    require(kind in ('angular', 'contraction'), 'unknown family')
    require(scale % 8 == 0, "scale")
    out, imag = defaultdict(int), defaultdict(int)
    for i, j in product(COL, repeat=2):
        same = (i < 3) == (j < 3)
        y = neg(i)
        for a, b, c, d in product(ALL, repeat=4):
            n = tr2(a, b)
            m = tr2(a, b, y)
            if n == m == (0, 0):
                continue
            A = times(n, tr2(c, d, y, j))
            B = times(n, tr2(c, d, j, y))
            C = times(n, tr2(c, y, d, j))
            D = times(m, tr2(c, d, j))
            key = i, j, *sorted((a, b, c, d))
            for h, bag in enumerate((out, imag)):
                # In this inner loop V, I and L have been multiplied by 8.
                V = A[h]+B[h]-2*D[h]
                I = A[h]+B[h]-2*C[h]
                L = 2*(C[h]-D[h])
                if kind == 'angular':
                    values = (9*V-4*I, 3*V+5*I, 3*I) if same else (-4*V-5*L, -4*V-5*L, 0)
                elif kind == 'contraction':
                    if same:
                        values = ((8 if i < 3 else 24)*V, 9*I)
                    else:
                        values = (15*V+9*L,)
                for e, value in enumerate(values):
                    if value:
                        bag[e, *key] += value*(scale//8)
    require(all(x == 0 for x in imag.values()), "imaginary coefficients")
    return {k: v for k, v in out.items() if v}


def vectors(w):
    return [(i, j, s) for i, j in combinations_with_replacement(ALL, 2)
            for s in COL if join(join(i, j), s) == w]


def actions():
    for sign, other, exchange in product((1, -1), (1, -1), (False, True)):
        perm = []
        for i in ALL:
            a, b = divmod(i, 3)
            a, b = sign*a % 3, other*b % 3
            perm.append(3*b+a if exchange else 3*a+b)
        yield perm


def angular(blocks):
    require(len(blocks) == 6, "six Gram matrices required")
    data = [read(t, 40 if i < 3 else 20) for i, t in enumerate(blocks)]
    scale = 8*lcm(*(d for d, matrix in data))
    target = coefficients(scale, 'angular')
    out = defaultdict(int)
    ranks = []
    for block, (den, matrix) in enumerate(data):
        ranks.append(psd(matrix))
        w = REP[block % 3]
        prefactor = scale*len({f[w] for f in actions()})//(8*den)
        rows = vectors(w)
        require(len(rows) == 20, "Weyl rows")
        for f in actions():
            v = [(f[i], f[j], f[s]) for i, j, s in rows]
            for p, row in enumerate(matrix):
                i, j, a = v[p % 20]
                for q, value in enumerate(row):
                    k, l, b = v[q % 20]
                    e = p//20 + q//20 + (block//3)
                    key = e, a, b, *sorted((neg(i), neg(j), k, l))
                    out[key] += prefactor*value
    require({k: v for k, v in out.items() if v} == target, "coefficient mismatch")
    return ranks, [sum(k[0] == i for k in target) for i in range(3)]


def weighted(blocks):
    require(len(blocks) == 8, "eight Gram matrices required")
    data = [read(t, 20) for t in blocks]
    scale = 8*lcm(*(d for d, _ in data))
    target = coefficients(scale, "contraction")
    out = defaultdict(int)
    ranks = []
    reps = (0, 1, 3, 4)
    group = list(actions())[::2]
    for block, (den, matrix) in enumerate(data):
        ranks.append(psd(matrix))
        w = reps[block % 4]
        prefactor = scale*len({f[w] for f in group})//(4*den)
        v0 = vectors(w)
        for f in group:
            v = [(f[i], f[j], f[s]) for i, j, s in v0]
            for p, row in enumerate(matrix):
                i, j, a = v[p]
                for q, value in enumerate(row):
                    k, l, b = v[q]
                    e = block//4 if (a < 3) == (b < 3) else 0
                    key = e, a, b, *sorted((neg(i), neg(j), k, l))
                    out[key] += prefactor*value
    require({k: v for k, v in out.items() if v} == target, "weighted mismatch")
    return ranks, [sum(k[0] == i for k in target) for i in range(2)]


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("angular.json").read_text())
    ranks, counts = angular(data)
    print("Ranks", *ranks)
    print("Verified coefficients by degree", *counts)

    d = json.loads(Path(__file__).with_name("coupled.json").read_text())
    ranks, counts = weighted(d)
    print("Weighted ranks", *ranks)
    print("Verified weighted coefficients", *counts)
