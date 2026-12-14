#!/usr/bin/env python3
"""Check the Bell lift of the four-setting array at every pair of labels.

Expand both inverse gates directly in bit coordinates. The sixteen
setting vectors in one sector are formal variables. Form their coefficient
Gram matrix before any scalar or vector values are assigned. Python 3.10+.
"""

from itertools import product

if not __debug__:
    raise SystemExit("Use ordinary Python without -O.")

BITS = range(2)
G = range(4)
SIGNS = (1, 1, -1, 1)
P = (
    ((1, 0), (0, 1)),
    ((0, 1), (1, 0)),
    ((0, -1), (1, 0)),
    ((1, 0), (0, -1)),
)


def chi(i, j):
    return (-1) ** ((i & 1) * (j >> 1) + (i >> 1) * (j & 1))


def ket(i, k, a, b):
    # sqrt(2) times (p_i^T tensor I) beta_k, in component (a,b).
    return sum(P[i][t][a] * P[k][t][b] for t in BITS)


def gate(i, k, a, b, u, d):
    # Twice the coefficient of the i-th summand of W, from ud to ab.
    return ket(i, k, a, b) * P[i][d][u]


def coefficients(k, t, l, h, i, j):
    out = {}
    for u, v, a, b, c, d in product(BITS, repeat=6):
        y = 0
        for e in BITS:
            y += h * SIGNS[l] * gate(i, k, a, b, u, e) * gate(j, l, d, c, v, e)
            y += t * SIGNS[k] * gate(i, k, b, a, v, e) * gate(j, l, c, d, u, e)
        # Each gate contributes factor 2 and the mixed free input contributes 2.
        out[u, v, a, b, c, d] = y
    return out


def check(k, t, l, h):
    positive = t * h * chi(k, l) == 1
    rows = {}
    for i, j in product(G, repeat=2):
        v = coefficients(k, t, l, h, i, j)
        sigma = t * h * chi(k, l) * chi(i ^ l, j ^ k)
        assert sum(a*a for a in v.values()) == 16 * (1 + sigma)
        for w in rows.values():
            assert sum(a * w[y] for y, a in v.items()) == 0
        rows[i, j] = v
        for a, b in product(BITS, repeat=2):
            u0 = sum(v[x, y, x, y, a, b] for x, y in product(BITS, repeat=2))
            u1 = sum(v[x, y, a, b, x, y] for x, y in product(BITS, repeat=2))
            ref = 4 * h * SIGNS[k] * chi(k, l) * ket(k, l, a, b)
            assert u0 == (ref if positive and j == k else 0)
            assert u1 == (ref if positive and i == l else 0)


if __name__ == "__main__":
    for k, l, t, h in product(G, G, (1, -1), (1, -1)):
        check(k, t, l, h)
    print("All 64 sector Grams and both endpoint contractions verified.")
