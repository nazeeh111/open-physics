"""Exact verification of the qutrit operator inequality.

The coordinates of each diagonal observable are ordered as its mean,
the constant term of the centered observable and its two nonzero Weyl
frequencies. This uses the coordinate conventions of the centered Jordan
product certificates in "Sharp information exclusion for two qutrit bases".
The target polynomial, matrices and comparison are specific to this paper.
"""

import json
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


# Coefficients of the inequality as stated, with no optimization step.
LAM, KAPPA, BETA = F(1, 5), F(483, 100), F(1, 3)
K1, K2, COST = 5, F(9, 40), F(13, 1000)


def twice_cosine(first, second):
    """The two labels belong to the vertical and horizontal axes."""
    return -1 if first and second else 2


def subtract_target(total, scale):
    """Subtract the trace expression, including both orders of the settings."""
    for (a, b), (p, q) in product(MODES, repeat=2):
        # The first factor is a mode of J. In the term with Gamma(V,U o J),
        # the second pair indexes U and V. Dropping their two constants
        # together accounts for the subtraction of x z <J>.
        g = A[a] + B[b]
        h = A[p] + B[q]
        c = twice_cosine(A[a], B[b])
        f = twice_cosine(A[p], B[q])
        for i in D:
            j = neg(add(i, g, h))
            r = re(i, j, g, h)
            val = scale * KAPPA * LAM**2 * c * f * r / 8  # <J^2>
            for u, v, w in ((A[p], B[q], B[b]), (B[q], A[p], A[a])):
                e = twice_cosine(u, w)
                m = add(u, g)
                val -= scale * LAM * c * e * (re(i, j, v, m) + 2 * re(i, v, j, m)) / 24
            # Cross terms of the two centered observables, one per order.
            if (not p and not b) or (not q and not a):
                val -= scale * BETA * (r + 2 * re(i, g, j, h)) / 6
            # Weighted skew information and the two variances.
            if (not b and not q) or (not a and not p):
                val -= scale * (K1 * (r - re(i, g, j, h)) - COST * r) / 2
            # Correction with normalized qutrit trace.
            if a and b and p and q:
                for u, v, w, e in ((A[a], A[p], B[b], B[q]), (B[b], B[q], A[a], A[p])):
                    val -= scale * K2 * (re(i, j, u, v) - re(i, u, j, v)) * re(w, e) / 4
            require(val.denominator == 1, "nonintegral scaled coefficient")
            for t in D:  # multiply by tr(T^2)
                total[key((t, neg(t), i, j), (a, p), (b, q))] += int(val)


def check(blocks):
    require(len(blocks) == 3, "three matrices required")
    matrices = [unpack(q) for q in blocks]
    scale = lcm(8 * lcm(*(d for d, _ in matrices)), 720000)
    terms = defaultdict(int)
    grams(terms, scale, matrices)
    subtract_target(terms, scale)
    require(len(terms) == 5079, "unexpected number of monomials")
    require(not center(terms), "coefficient mismatch after centering")
    print("5079 monomial positions, zero reduced difference", flush=True)
    ranks = [rank_psd(g) for _, g in matrices]
    require(ranks == [64, 64, 64], "unexpected ranks")
    print("Positive semidefinite Gram matrices of ranks", *ranks)


if __name__ == "__main__":
    check(json.loads(Path(__file__).with_name("grams.json").read_text()))
