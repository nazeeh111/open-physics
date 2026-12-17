"""Integer verification of the sharp fourth-order inequality.

Coordinates 0,1,2,3 on either observable denote its mean followed by
the constant, positive and negative Fourier coefficients of its deviation.
Matrices are given before averaging over the eight symmetries.
"""

import json
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unpack(block, n=75):
    d, *rows = block
    require(type(d) is int and d > 0 and len(rows) == n, "bad denominator or size")
    g = []
    for i, row in enumerate(rows):
        require(len(row) == n - i and all(type(a) is int for a in row), "bad row")
        g.append([r[i] for r in g] + row)
    return d, g


def rank_psd(g):
    """Symmetric fraction-free elimination with a test for zero pivots."""
    a, r = 1, 0
    while g:
        b = g[0][0]
        require(b >= 0, "negative pivot")
        if b == 0:
            require(not any(g[0]), "nonzero row at zero pivot")
            g = [s[1:] for s in g[1:]]
            continue
        n = len(g)
        h = [[0] * (n - 1) for _ in range(n - 1)]
        for i in range(1, n):
            for j in range(1, i + 1):
                q, u = divmod(b * g[i][j] - g[i][0] * g[j][0], a)
                require(u == 0, "inexact division")
                h[i - 1][j - 1] = h[j - 1][i - 1] = q
        g, a, r = h, b, r + 1
    return r


D = range(9)
A = (0, 0, 1, 2)
B = (0, 0, 3, 6)
STAR = (0, 1, 3, 2)
MODES = (
    [(i, 0) for i in range(1, 4)]
    + [(0, j) for j in range(1, 4)]
    + [(i, j) for j in range(1, 4) for i in range(1, 4)]
)


def add(*args):
    return 3 * (sum(a // 3 for a in args) % 3) + sum(a % 3 for a in args) % 3


def neg(i):
    a, b = divmod(i, 3)
    return 3 * (-a % 3) + (-b % 3)


@cache
def re(*word):
    """Twice the real part of the normalized Weyl trace."""
    a = b = k = 0
    for i in word:
        c, d = divmod(i, 3)
        k += 2 * (b * c - a * d)
        a += c
        b += d
    if a % 3 or b % 3:
        return 0
    return 2 if k % 3 == 0 else -1


def key(t, a, b):
    return (*sorted(t), *sorted(a), *sorted(b))


def modes(h, labels):
    return [
        (i, j, p, q)
        for i, j in combinations_with_replacement(D, 2)
        for p, q in labels
        if add(i, j, A[p], B[q]) == h
    ]


def orbit(row):
    for a, b, swap in product((1, 2), (1, 2), (False, True)):

        def move(i, a=a, b=b, swap=swap):
            k, l = (i // 3 * b) % 3, (i * a) % 3
            return k + 3 * l if swap else 3 * k + l

        out = []
        for i, j, s, t in row:
            p = STAR[s] if a == 2 else s
            q = STAR[t] if b == 2 else t
            out.append((move(i), move(j), q, p) if swap else (move(i), move(j), p, q))
        yield out


def grams(total, scale, values, labels=MODES):
    for w, m, (den, g) in zip((0, 1, 4), (1, 4, 4), values):
        mul = scale // (8 * den) * m
        for rows in orbit(modes(w, labels)):
            require(len(rows) == len(g), "wrong coordinate count")
            for (i, j, a, b), data in zip(rows, g):
                for (k, l, c, d), v in zip(rows, data):
                    if v:
                        total[
                            key((neg(i), neg(j), k, l), (STAR[a], c), (STAR[b], d))
                        ] += mul * v


def target(total, scale):
    """Subtract the direct trace polynomial, before imposing centering."""
    b0, b1 = 1, 1
    k0, k1 = 6, 1
    for (a, b), (c, d) in product(MODES, repeat=2):
        g, h = A[a] + B[b], A[c] + B[d]
        p = -1 if a >= 2 and b >= 2 else 2
        q = -1 if c >= 2 and d >= 2 else 2
        for i in D:
            j = neg(add(i, g, h))
            r = re(i, j, g, h)
            val = p * q * r * (scale // 8)
            if (not a and not d) or (not b and not c):
                val += b0 * r * (scale // (2 * b1))
            if (not a and not c) or (not b and not d):
                val += k0 * (r - re(i, g, j, h)) * (scale // (2 * k1))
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
                        require(m == 2, "wrong leading term")
                        m = 1
                    u[s].append(v)
                    put(key((*t, j, k), *u), -m * n)
                    u[s].pop()
                return
        remainder[word] += n

    for word, n in total.items():
        put(word, n)
    return {w: v for w, v in remainder.items() if v}


def ordered(total, scale):
    """Add (R+E+F)/9 and subtract twice the unweighted skew correction."""
    for block in (MODES[:3], MODES[3:6], MODES[6:]):
        for (a, b), (c, d) in product(block, repeat=2):
            for i in D:
                j = neg(add(i, A[a], A[c], B[b], B[d]))
                v = 0
                for e, f, k, l in ((A[a], A[c], B[b], B[d]), (B[b], B[d], A[a], A[c])):
                    v += re(i, j, e, k, l, f) * (scale // 36)
                    if a and b:
                        v -= re(e, f) * (re(i, j, k, l) - re(i, k, j, l)) * (scale // 2)
                for s in D:
                    total[key((s, neg(s), i, j), (a, c), (b, d))] += v


def check(name):
    matrices = [unpack(q) for q in json.loads(Path(name).read_text())]
    require(len(matrices) == 3, "wrong number of blocks")
    scale = 8 * lcm(9, *(d for d, g in matrices))
    terms = defaultdict(int)
    grams(terms, scale, matrices)
    target(terms, scale)
    ordered(terms, scale)
    rem = center(terms)
    print("positions", len(terms), "reduced differences", len(rem), flush=True)
    require(not rem, "coefficient error at " + str(next(iter(rem), None)))
    ranks = [rank_psd(g) for _, g in matrices]
    print("ranks", ranks, flush=True)
    require(ranks == [63, 63, 63], "unexpected ranks")


if __name__ == "__main__":
    check(Path(__file__).with_name("sharp.json"))
