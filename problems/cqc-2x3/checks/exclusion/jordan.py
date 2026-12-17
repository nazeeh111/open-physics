#!/usr/bin/env python3
"""Integer verification of the centered Jordan product bounds.

Coordinates 0,1,2,3 on either observable denote its mean followed by
the constant, positive and negative Fourier coefficients of its deviation.
Matrices are given before averaging over the eight symmetries.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import lcm
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unpack(block, n=75):
    d, *rows = block
    require(type(d) is int and d > 0 and len(rows) == n, 'bad denominator or size')
    g = []
    for i, row in enumerate(rows):
        require(len(row) == n-i and all(type(a) is int for a in row), 'bad row')
        g.append([r[i] for r in g]+row)
    return d, g


def rank_psd(g):
    """Symmetric fraction-free elimination with a test for zero pivots."""
    a, r = 1, 0
    while g:
        b = g[0][0]
        require(b >= 0, 'negative pivot')
        if b == 0:
            require(not any(g[0]), 'nonzero row at zero pivot')
            g = [s[1:] for s in g[1:]]
            continue
        n = len(g)
        h = [[0]*(n-1) for _ in range(n-1)]
        for i in range(1, n):
            for j in range(1, i+1):
                q, u = divmod(b*g[i][j]-g[i][0]*g[j][0], a)
                require(u == 0, 'inexact division')
                h[i-1][j-1] = h[j-1][i-1] = q
        g, a, r = h, b, r+1
    return r


D = range(9)
A = (0, 0, 1, 2)
B = (0, 0, 3, 6)
STAR = (0, 1, 3, 2)
MODES = ([(i, 0) for i in range(1, 4)] + [(0, j) for j in range(1, 4)]
         + [(i, j) for j in range(1, 4) for i in range(1, 4)])


def add(*args):
    return 3*(sum(a//3 for a in args) % 3) + sum(a % 3 for a in args) % 3


def neg(i):
    a, b = divmod(i, 3)
    return 3*(-a % 3)+(-b % 3)


@cache
def re(*word):
    """Twice the real part of the normalized Weyl trace."""
    a = b = k = 0
    for i in word:
        c, d = divmod(i, 3)
        k += 2*(b*c-a*d)
        a += c
        b += d
    if a % 3 or b % 3:
        return 0
    return 2 if k % 3 == 0 else -1


def key(t, a, b):
    return (*sorted(t), *sorted(a), *sorted(b))


def modes(h, labels):
    return [(i, j, p, q) for i, j in combinations_with_replacement(D, 2)
            for p, q in labels if add(i, j, A[p], B[q]) == h]


def orbit(row):
    for a, b, swap in product((1, 2), (1, 2), (False, True)):
        def move(i):
            k, l = (i//3 * b) % 3, (i*a) % 3
            return k+3*l if swap else 3*k+l
        out = []
        for i, j, s, t in row:
            p = STAR[s] if a == 2 else s
            q = STAR[t] if b == 2 else t
            out.append((move(i), move(j), q, p) if swap else (move(i), move(j), p, q))
        yield out


def grams(total, scale, values, labels=MODES):
    for w, m, (den, g) in zip((0, 1, 4), (1, 4, 4), values):
        mul = scale//(8*den)*m
        for rows in orbit(modes(w, labels)):
            require(len(rows) == len(g), 'wrong coordinate count')
            for (i, j, a, b), data in zip(rows, g):
                for (k, l, c, d), v in zip(rows, data):
                    if v:
                        total[key((neg(i), neg(j), k, l), (STAR[a], c),
                                  (STAR[b], d))] += mul*v


def target(total, scale, beta, kappa):
    """Subtract the direct trace polynomial, before imposing centering."""
    b0, b1 = beta
    k0, k1 = kappa
    for (a, b), (c, d) in product(MODES, repeat=2):
        g, h = A[a]+B[b], A[c]+B[d]
        p = -1 if a >= 2 and b >= 2 else 2
        q = -1 if c >= 2 and d >= 2 else 2
        for i in D:
            j = neg(add(i, g, h))
            r = re(i, j, g, h)
            val = p*q*r*(scale//8)
            if (not a and not d) or (not b and not c):
                val += b0*r*(scale//(2*b1))
            if (not a and not c) or (not b and not d):
                val += k0*(r-re(i, g, j, h))*(scale//(2*k1))
            for l in D:
                total[key((l, neg(l), i, j), (a, c), (b, d))] -= val


def center(total):
    """Reduce t_1^2 a_2 and t_3^2 b_2 using the two trace equalities."""
    remainder = defaultdict(int)

    def put(word, n):
        if not n:
            return
        t = list(word[:4])
        u = [list(word[4:6]), list(word[6:])]
        for s, (i, c) in enumerate(((1, A), (3, B))):
            if t.count(i) >= 2 and 2 in u[s]:
                t.remove(i)
                t.remove(i)
                u[s].remove(2)
                for v, j in product(range(1, 4), D):
                    k = neg(add(c[v], j))
                    if j > k or (j == i and k == i):
                        continue
                    m = re(j, k, c[v])
                    if j == k:
                        require(m == 2, 'wrong leading term')
                        m = 1
                    u[s].append(v)
                    put(key((*t, j, k), *u), -m*n)
                    u[s].pop()
                return
        remainder[word] += n

    for word, n in total.items():
        put(word, n)
    return {w: v for w, v in remainder.items() if v}


def verify(filename, beta, kappa):
    values = [unpack(block) for block in json.loads(Path(filename).read_text())]
    require(len(values) == 3, 'need three matrices')
    scale = 8*lcm(*(d for d, _ in values), beta[1], kappa[1])
    terms = defaultdict(int)
    grams(terms, scale, values)
    target(terms, scale, beta, kappa)
    left = center(terms)
    require(not left, 'coefficient mismatch at '+str(next(iter(left), None)))
    ranks = [rank_psd(g) for _, g in values]
    require(ranks == [52, 53, 54], 'unexpected ranks')
    print(filename.name, 'ranks', ranks, 'zero remainder, verified')


def moment_target(total, scale):
    """Subtract the product-of-second-moments polynomial."""
    cells = list(product((1, 2, 3), repeat=2))
    for (a, b), (c, d) in product(cells, repeat=2):
        g, h = A[a]+B[b], A[c]+B[d]
        p, q = re(A[a], B[b], neg(g)), re(A[c], B[d], neg(h))
        for i in D:
            j = neg(add(i, g, h))
            val = p*q*re(i, j, g, h)*(scale//8)
            for e, f, k, l in ((A[a], A[c], B[b], B[d]), (B[b], B[d], A[a], A[c])):
                val += re(e, f)*(re(i, j, k, l)-re(i, k, j, l))*(scale//4)
            for s in D:
                total[key((s, neg(s), i, j), (a, c), (b, d))] -= val
                u, v = neg(add(i, A[a], A[c])), neg(add(s, B[b], B[d]))
                total[key((i, u, s, v), (a, c), (b, d))] += (
                    re(i, u, A[a], A[c])*re(s, v, B[b], B[d])*(scale//36))


def moments(filename):
    values = [unpack(block, 45) for block in json.loads(Path(filename).read_text())]
    require(len(values) == 3, 'need three matrices')
    scale = 72*lcm(*(d for d, _ in values))
    terms = defaultdict(int)
    grams(terms, scale, values, MODES[6:])
    moment_target(terms, scale)
    require(not any(terms.values()), 'moment coefficient mismatch')
    ranks = [rank_psd(g) for _, g in values]
    require(ranks == [35, 36, 37], 'unexpected moment ranks')
    print(filename.name, 'ranks', ranks, 'all coefficients verified')



if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    moments(root/'moments.json')
    verify(root/'jordan.json', (1, 1), (7, 5))
    verify(root/'reinforced.json', (4, 3), (4, 1))
