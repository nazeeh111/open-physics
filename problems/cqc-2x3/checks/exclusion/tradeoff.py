#!/usr/bin/env python3
"""Exact rational certificate for two qutrit measurement channels.

All Weyl traces are evaluated in pairs representing a + b i sqrt(3).
The two matrix polynomials contain real coefficients, checked here too.
No floating point arithmetic or third-party modules are used.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path
import json


def require(condition, why):
    if not condition:
        raise ValueError(why)


def unpack(record):
    d, *rows = record
    require(type(d) is int and d > 0 and len(rows) == 20, 'block format')
    g = []
    for i, row in enumerate(rows):
        require(len(row) == 20 - i and all(type(v) is int for v in row), 'row format')
        g.append([r[i] for r in g] + row)
    return d, g


def psd(g):
    """Schur complementation over integers, skipping only all-zero rows."""
    rank = 0
    while g:
        a = g[0][0]
        require(a >= 0, 'negative pivot')
        if not a:
            require(not any(g[0]), 'nonzero row with zero diagonal')
            g = [r[1:] for r in g[1:]]
            continue
        rank += 1
        h = [[a * t - r[0] * s for s, t in zip(g[0][1:], r[1:])] for r in g[1:]]
        m = gcd(*(x for r in h for x in r))
        g = [[x // m for x in r] for r in h] if m > 1 else h
    return rank


D = range(9)
A = (1, 2, 3, 6)


def add(a, b):
    return 3 * ((a // 3 + b // 3) % 3) + (a + b) % 3


def neg(a):
    return 3 * ((-(a // 3)) % 3) + (-a) % 3


def times(p, q):
    return p[0]*q[0] - 3*p[1]*q[1], p[0]*q[1] + p[1]*q[0]


@lru_cache(None)
def trace(*word):
    """Twice the trace of the indicated product, W(a,b) = omega^(2ab) S^a Z^b."""
    a = b = phase = 0
    for k in word:
        c, d = divmod(k, 3)
        phase += 2 * (b*c - a*d)
        a += c
        b += d
    if a % 3 or b % 3:
        return 0, 0
    return ((6, 0), (-3, 3), (-3, -3))[phase % 3]


@lru_cache(None)
def rows(weight):
    return [(i, j, a) for i, j in combinations_with_replacement(D, 2) for a in A
            if add(add(i, j), a) == weight]


def target():
    # In each diagonal group certify V (or 3V) and 2I separately.
    # For the off-diagonal blocks certify their sum, c + 2m.
    # All coefficients are scaled by 8 to clear the halves in the traces.
    out = defaultdict(int)
    imag = defaultdict(int)
    for a, b in product(A, repeat=2):
        y = neg(a)
        for i, j in product(D, repeat=2):
            n, p = trace(i, j), trace(i, j, y)
            if n == p == (0, 0):
                continue
            for k, h in product(D, repeat=2):
                u = times(n, trace(k, h, y, b))
                v = times(n, trace(k, h, b, y))
                w = times(n, trace(k, y, h, b))
                r = times(p, trace(k, h, b))
                key = (a, b, *sorted((i, j, k, h)))
                for d, tab in enumerate((out, imag)):
                    arith = u[d] + v[d]
                    if (a < 3) == (b < 3):
                        tab[(0,) + key] += (1 if a < 3 else 3) * (arith - 2*r[d])
                        tab[(1,) + key] += 2 * (arith - 2*w[d])
                    else:
                        tab[(2,) + key] += arith + 4*w[d] - 6*r[d]
    require(not any(imag.values()), 'unexpected imaginary coefficient')
    return out


def expand(grams):
    common = lcm(*(d for d, _ in grams.values()))
    result = defaultdict(int)
    for which in (0, 1):
        for weight in D:
            a, b = divmod(weight, 3)
            rep = 3 * int(a != 0) + int(b != 0)
            den, g = grams[which, rep]
            def f(i):
                return 3 * ((i // 3 * (a or 1)) % 3) + (i * (b or 1)) % 3
            u = [rows(rep).index((*sorted((f(i), f(j))), f(s))) for i, j, s in rows(weight)]
            require(sorted(u) == list(range(20)), 'transport')
            for l, (i, j, s) in enumerate(rows(weight)):
                for r, (k, m, t) in enumerate(rows(weight)):
                    group = which if (s < 3) == (t < 3) else 2
                    key = (group, s, t, *sorted((neg(i), neg(j), k, m)))
                    result[key] += g[u[l]][u[r]] * (common // den)
    return common, result


def verify(path=Path(__file__).with_name('profile-grams.json')):
    raw = json.loads(Path(path).read_text())
    require(len(raw) == 8, 'number of Gram blocks')
    blocks = {k: unpack(g) for k, g in zip(product((0, 1), (0, 1, 3, 4)), raw)}
    print('PSD ranks', [psd(g) for d, g in blocks.values()])
    n, actual = expand(blocks)
    expected = target()
    keys = set(actual) | set(expected)
    for k in sorted(keys):
        require(8 * actual[k] == n * expected[k], 'coefficient mismatch at ' + str(k))
    print('All', len(keys), 'coefficient positions in the union of the expansions agree.')


if __name__ == '__main__':
    verify()
