"""Exact verification of the qutrit operator inequality.

The coordinates of each diagonal observable are ordered as its mean,
the constant term of the centered observable and its two nonzero Weyl
frequencies. This uses the coordinate conventions of the centered Jordan
product certificates in "Sharp information exclusion for two qutrit bases".
The trace expansion, centering and elimination follow the verification in
'Complementary correlations near two fair qubit readouts', with four
frequency representatives and separate parameters in the two orientations.
"""

import sys
from collections import defaultdict
from fractions import Fraction as F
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
    for a, b in product((1, 2), (1, 2)):

        def move(i, a=a, b=b):
            k, l = (i // 3 * b) % 3, (i * a) % 3
            return 3 * k + l

        out = []
        for i, j, s, t in row:
            p = STAR[s] if a == 2 else s
            q = STAR[t] if b == 2 else t
            out.append((move(i), move(j), p, q))
        yield out


def grams(total, scale, values, labels=MODES):
    for w, m, (den, g) in zip((0, 1, 3, 4), (1, 2, 2, 4), values):
        mul = scale // (4 * den) * m
        for rows in orbit(modes(w, labels)):
            require(len(rows) == len(g), "wrong coordinate count")
            for (i, j, a, b), data in zip(rows, g):
                for (k, l, c, d), v in zip(rows, data):
                    total[
                        key((neg(i), neg(j), k, l), (STAR[a], c), (STAR[b], d))
                    ] += mul * v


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


P, Q, R = map(F, ("0.094", "0.193", "0.204"))
COST = F("1.4")
TIME = F(60, 17)
K1, K2, GAP = F("4.85"), F("0.099"), F("0.0005")


def vertex(i):
    l = 1 + F(i % 2, 40)
    g = F("0.0087") * (i // 2)
    c = l / 3 + (2 - l) * g
    return l, g, c, F("0.0195") * (i // 2)


def cosine(a, b):
    return F(-1, 2) if a and b else F(1)


def entry(a, b):
    if a and b:
        return P * cosine(A[a], B[b])
    return Q if a else R


@cache
def orientation(v, i, j, a, b, p, q):
    """Half of one orientation. No symmetry between the parameters is assumed."""
    l, g, c, e = vertex(v)
    m, n = A[a] + B[b], A[p] + B[q]
    z1 = int(b == 0)
    z2 = int(q == 0)
    h1 = entry(a, b)
    h2 = entry(p, q)
    cost = COST * h1 * h2 + TIME * (h1 - g * z1) * (h2 - g * z2) + e * z1 * z2
    # The cost contains half the real normalized trace against T^2.
    val = -cost * re(i, j, m, n) / 4
    h = add(A[p], m)
    t = h1 * cosine(A[p], B[b]) * (l if p == 0 else 1)
    # V is either the B-mode or the mean z. The term with both
    # means has already canceled from the target.
    val += t * (re(i, j, B[q], h) + 2 * re(i, B[q], j, h)) / 6
    if z1 and not p:
        val += c * (re(i, j, m, n) + 2 * re(i, m, j, n)) / 6
    return val


def transpose(i):
    return 3 * (i % 3) + i // 3


@cache
def skew(i, j, a, b, p, q):
    m, n = A[a] + B[b], A[p] + B[q]
    val = F(0)
    if (not b and not q) or (not a and not p):
        h = re(i, j, m, n)
        val += (K1 * (h - re(i, m, j, n)) - GAP * h) / 2
    if a and b and p and q:
        for u, v, w, s in ((A[a], A[p], B[b], B[q]), (B[b], B[q], A[a], A[p])):
            val += K2 * (re(i, j, u, v) - re(i, u, j, v)) * re(w, s) / 4
    return val


def subtract(total, scale, v, w):
    for (a, b), (p, q), i in product(MODES, MODES, D):
        j = neg(add(i, A[a], B[b], A[p], B[q]))
        y = skew(i, j, a, b, p, q) + orientation(v, i, j, a, b, p, q)
        y += orientation(w, transpose(i), transpose(j), b, a, q, p)
        val = scale * y
        require(val.denominator == 1, "inexact denominator")
        for t in D:
            total[key((t, neg(t), i, j), (a, p), (b, q))] -= int(val)


def verify(pair, blocks):
    require(len(blocks) == 4, "four blocks required")
    g = [unpack(b) for b in blocks]
    total = defaultdict(int)
    scale = lcm(1_632_000_000_000, *(4 * d for d, _ in g))
    grams(total, scale, g)
    subtract(total, scale, *map(int, pair))
    require(len(total) == 5115, "wrong number of positions")
    require(not center(total), "coefficient mismatch")
    ranks = [rank_psd(x) for _, x in g]
    require(ranks == [64] * 4, "unexpected ranks")
    print(pair, len(total), "positions, zero reduced difference, ranks", *ranks, flush=True)


def main():
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from grams import read_file
    data = read_file(Path(__file__).with_name("small.gz"))
    pairs = [str(i) + str(j) for i in range(4) for j in range(i + 1)]
    require(set(data) == set(pairs), "wrong parameter pairs")
    for name in pairs:
        verify(name, data[name])


if __name__ == "__main__":
    main()
