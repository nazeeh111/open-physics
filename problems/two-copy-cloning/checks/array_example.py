#!/usr/bin/env python3
"""Dyadic check of both directions of the Bell-basis construction.

A two by three input has different row and column averages. The optimal
endpoint has a nonzero skew part. This is an example, not an upper bound.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

G = range(4)
bits = range(2)
rs = (1, 1, -1, 1)
d = 5
pauli = (((1, 0), (0, 1)), ((0, 1), (1, 0)),
         ((0, -1), (1, 0)), ((1, 0), (0, -1)))
# The column labelled j is sent to column-image b[j].
bob = [(0, 1, 2), (1, 0, 2), (0, 2, 1), (1, 2, 0)]
labels = ((0, 1), (2, -1), (1, 1), (2, 1), (3, -1))
Y = ((1, 1, 1), (1, 0, 0))  # denominator two


def character(i, j):
    return rs[i]*rs[j]*rs[i ^ j]


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(r, c, strict=True)) for c in cols] for r in a]


def norm(a):
    return sum(x*x for row in a for x in row)


def plus(a, b):
    return [[x+y for x, y in zip(r, c, strict=True)] for r, c in zip(a, b, strict=True)]


def scale(a, x):
    return [[x*y for y in row] for row in a]


def external():
    R = T = Tp = diff = 0
    for a, b in product(bits, range(3)):
        k, t = labels[a]
        l, h = labels[2+b]
        sign = t*h*character(k, l)
        z = [[mul(pauli[i], Y)[a][bob[j].index(b)] for j in G] for i in G]
        R += F(sign*sum(character(i ^ l, j ^ k)*z[i][j]**2
                        for i, j in product(G, repeat=2)), 16)
        if sign == 1:
            u, v = F(sum(r[k] for r in z), 8), F(sum(z[l]), 8)
            T += u*u
            Tp += v*v
            diff += (u-v)**2
    return R, T, Tp, diff


def gate(i, j, r, k, l, a):
    # This constructs twice the lifted gate. The two Bell vectors
    # contribute a common denominator two.
    out = 0
    for t in G:
        p = pauli[t]
        row = sum(p[x][i]*pauli[labels[r][0]][x][j] for x in bits)
        entry = 0
        if r < 2 and a < 2:
            entry = p[r][a]
        if r >= 2 and a >= 2:
            entry = int(bob[t][a-2] == r-2)
        out += row*entry*p[l][k]
    return out


def xentry(a, b):
    if a < 2 <= b:
        return Y[a][b-2]
    if b < 2 <= a:
        return Y[b][a-2]
    return 0


def check():
    data = external()
    assert data == (F(1, 4), F(3, 16), F(3, 8), F(5, 16))
    R, u, v, diff = data
    expected = R+4*(u+v)-diff  # s=3
    ix = list(product(bits, bits, range(d)))
    small = list(product(bits, range(d)))
    U = [[gate(*a, *b) for b in ix] for a in ix]
    assert mul(transpose(U), U) == [[4*(a == b) for b in ix] for a in ix]
    X = [[xentry(a,b)*(i == j) for j,b in small] for i,a in small]
    assert norm(X) == 16
    h = [r*t for r, (_, t) in zip((rs[k] for k, _ in labels), labels, strict=True)]
    blocks = [[row[i*2*d:(i+1)*2*d] for row in U] for i in bits]
    full = []
    for i, j in product(bits, repeat=2):
        swapped = [[h[r]*x for x in blocks[j][(2*b+a)*d+r]] for a,b,r in ix]
        f = mul(mul(blocks[i], X), transpose(swapped))
        full.append(plus(f, transpose(f)))  # denominator 16
    z = [[sum(full[g][g*d+r][c] for g in G) for c in range(4*d)] for r in range(d)]
    dz = [[z[c][g*d+r] for g,c in product(G,range(d))] for r in range(d)]
    assert z != dz
    endpoint = plus(scale(z, 3), dz)  # denominator 128
    m = 2*(1+F(norm(endpoint), 128**2))
    n = 0
    for g in G:
        e = [[0]*(4*d) for _ in ix]
        e[g*d:(g+1)*d] = endpoint
        n += F(norm(plus(scale(full[g], 8), plus(e, transpose(e)))), 128**2)
    assert (n,m) == (F(795,32), F(121,32))
    assert (n-7*m)/2 == expected-3 == F(-13,16)
    print('two-sided array', *data, 'numerator', n, 'mass', m, 'excess', expected-3)


if __name__ == '__main__':
    check()
