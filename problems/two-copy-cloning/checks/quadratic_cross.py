#!/usr/bin/env python3
"""Second check of the quadratic obstruction.

This script changes from Fourier labels to the eight projection labels.
It checks the common output spaces directly and tests both signs and
all four shifts in the diagonal equalities. Four leading-minor tests
on character blocks replace the rounded factor in quadratic.py.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json

if not __debug__:
    raise SystemExit("Do not use -O.")

TAG = "d4c27ac0d3418dde20fc2a3dd1182195ffb4f662d7d6083975dfae5e20a2d68c"
bits = range(4)
outputs = range(8)
labels = list(product(bits, outputs, bits))
# The order here is j, d, k. Collapse all copies of j=k,d=0.
words = [(0, 0, 0)] + [(j, d, k) for j, d, k in labels if d or j != k]
assert len(words) == 125


def chi(i, j):
    return (-1) ** (((i & 1) & (j >> 1)) ^ ((i >> 1) & (j & 1)))


# The high bit represents the negative sign for an output, and the
# sign exponent for a Fourier label.
def character(a, d):
    return chi(a & 3, d & 3) * (-1 if a & d & 4 else 1)


def pd(A):
    n = len(A)
    div = 1
    for k in range(n):
        pivot = A[k][k]
        assert pivot > 0
        for j in range(k + 1, n):
            c = A[j][k]
            for i in range(j, n):
                a, b = divmod(A[i][j] * pivot - A[i][k] * c, div)
                assert b == 0
                A[i][j] = a
        div = pivot
    return div.bit_length()


def sectors(H):
    # Translate the first index i after a diagonal sign change.
    n = len(words)
    blocks = []
    for i in bits:
        blocks.append([[character(i, u) * H[n*i+a][b]
                        for b in range(n)] for a, (_, u, _) in enumerate(words)])
    for a, (_, u, _) in enumerate(words):
        for b, (_, v, _) in enumerate(words):
            for i, j in product(bits, repeat=2):
                h = character(i, u) * character(j, v) * H[n*i+a][n*j+b]
                assert h == blocks[i ^ j][a][b]
    for c in bits:
        A = [[sum(chi(c, t) * B[a][b] for t, B in enumerate(blocks))
              for b in range(n)] for a in range(n)]
        assert all(A[j][i] == a for i, row in enumerate(A) for j, a in enumerate(row))
        print("Character", c, "determinant bit length", pd(A), flush=True)


def untransform(H):
    # Rows are indexed by j,b,k of the projection letter. Each vector
    # after this expansion is eight times its physical size.
    mask = []
    for j, a, k in labels:
        mask.append([(words.index((j, d, k)) if j != k or d else 0, character(a, d))
                     for d in outputs])
    T = [[sum(s * row[125*i+p] for p, s in v)
          for i in bits for v in mask] for row in H]
    return [[sum(s * T[125*i+p][j] for p, s in v)
             for j in range(512)] for i in bits for v in mask]


def at(i, j, a, k):
    return ((4*i + j)*8 + a)*4 + k


def readout(Z):
    # The projected columns for different labels are orthogonal,
    # with the same Gram matrix for each value of j.
    for i, k, h, m, a in product(bits, bits, bits, bits, outputs):
        value = Z[at(i, 0, a, k)][at(h, 0, a, m)]
        for j, b in product(bits, outputs):
            assert Z[at(i, j, a, k)][at(h, j, b, m)] == (value if a == b else 0)
    # Decompose the sixteen diagonal products of each w_i with w_h.
    for i, h, j, k in product(bits, repeat=4):
        z = sum(Z[at(i,j,a,j)][at(h,k,b,k)] for a,b in product(outputs, repeat=2))
        assert z == 64 * (40_000_000 if i == h else 36_109_200)


def moment_test(Z):
    # The blocks are direct summands. Recode the labels in each of
    # the eight summands, then compare all conditional Gram matrices.
    base = None
    for i in bits:
        ix = []
        for v, e in product(bits, (1,-1)):
            ix.append([at(i, j ^ v, a ^ (4 if e*chi(a & 3, v) < 0 else 0), k ^ v)
                       for j, a, k in labels])
        M = [[sum(Z[p][q] for p, q in zip(r, c, strict=True))
              for c in zip(*ix, strict=True)] for r in zip(*ix, strict=True)]
        if base is None:
            base = M
        assert base == M


def evaluate(Z):
    r = a = b = c = 0
    for i, j, label in product(bits, bits, outputs):
        value = Z[at(i, j, label, j)][at(i, j, label, j)]
        r += chi(i, j) * character(label, 4 + j) * value
    for l, j, k in product(bits, repeat=3):
        # All three terms are inner products in the range of Q_(l,+).
        a += Z[at(j, 0, l, 0)][at(k, 0, l, 0)]
        b += Z[at(l, 0, l, j)][at(l, 0, l, k)]
        c += Z[at(j, 0, l, 0)][at(l, 0, l, k)]
    d = 64 * 40_000_000
    print("Four quantities", Fraction(r, 4*d), *(Fraction(y, 16*d) for y in (a,b,c)))
    for x, y, t in [(261, 50, Fraction(458265831, 1312420000000)),
                    (2601, 500, Fraction(155450092137, 4653715000000))]:
        s = Fraction(x, y)
        excess = (4*r + 8*(a+b)/(s-1) - 8*(a+b-2*c)/(s*s-1))/(16*d) - s
        print("s", s, "excess", excess)
        assert excess == t


def main():
    blob = Path(__file__).with_name("quadratic.json.gz").read_bytes()
    assert sha256(blob).hexdigest() == TAG
    H = json.loads(gzip.decompress(blob))
    assert len(H) == 500
    for i, row in enumerate(H):
        assert len(row) == i + 1 and all(type(t) is int for t in row)
        row.extend(H[j][i] for j in range(i + 1, len(H)))
    sectors(H)
    Z = untransform(H)
    readout(Z)
    moment_test(Z)
    evaluate(Z)


if __name__ == "__main__":
    main()
