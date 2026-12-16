#!/usr/bin/env python3
"""Independent exact geometry and transfer checks for the diagonal construction."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def matsquare(a):
    at = list(zip(*a))
    return [[sum(x*y for x, y in zip(row, col)) for col in at] for row in a]


def product_transpose(a):
    return [[sum(x*y for x, y in zip(row, col)) for col in a] for row in a]


def trace_with_shift(a, basis, step):
    idx = {x: i for i, x in enumerate(basis)}
    return sum(a[i][idx[x[step:]+x[:step]]] for i, x in enumerate(basis))


def nearest_neighbor(L, b):
    # Scalar two-spin system with nontrivial momentum sectors.
    spins = list(product((-1, 1), repeat=L))
    def weight(x, y):
        return b if x == y else 1

    def ring(x):
        return prod(weight(s, t) for s, t in zip(x, x[1:]+x[:1]))

    def cross(x, y):
        return prod(weight(s, t) for s, t in zip(x, y))

    # B takes even to odd q, with even vertices at m=2i.
    diagonal = [[cross(x, y)*cross(x, y[-1:]+y[:-1]) for y in spins] for x in spins]
    axis = [[ring(x)*cross(x, y) for y in spins] for x in spins]
    D = product_transpose(diagonal)
    assert all(D[i][j]*D[i][j] <= D[i][i]*D[j][j]
               for i in range(len(spins)) for j in range(len(spins)))
    N = matsquare(D)
    axis2 = matsquare(axis)
    if L == 4:
        lhs = sum(N[i][i] for i in range(len(N)))
        shifted = trace_with_shift(N, spins, L//2)
        expected = sum(axis2[i][j]*axis2[j][i]
                       for i in range(len(spins)) for j in range(len(spins)))
    else:
        assert L == 6
        lhs = sum(N[i][j]*D[j][i]
                  for i in range(len(N)) for j in range(len(N)))
        shifted = sum(N[i][j]*D[j][i%8*8+i//8]
                      for i in range(len(N)) for j in range(len(N)))
        axis4 = matsquare(axis2)
        expected = sum(axis2[i][j]*axis4[j][i]
                       for i in range(len(N)) for j in range(len(N)))
    assert shifted == expected and shifted != lhs

    # Untwisted two-layer and four-layer traces correspond to axis shifts
    # on the 2L circle. The latter test uses one explicit intermediate layer.
    long = list(product((-1, 1), repeat=2*L))
    assert sum(D[i][i] for i in range(len(D))) == sum(
        ring(x)*cross(x, x[1:]+x[:1]) for x in long)
    if L == 4:
        twisted = sum(ring(x)*ring(y)*cross(x, y)*cross(y, x[2:]+x[:2])
                      for x in long for y in long)
        assert sum(N[i][i] for i in range(len(N))) == twisted
    return expected, lhs


def layers(L, P):
    assert L % 2 == 0
    vertices = list(product(range(L), range(L), range(P), range(P)))
    shape = (L, L, P, P)

    def shift(x, i, k=1):
        return x[:i]+((x[i]+k) % shape[i],)+x[i+1:]

    def coords(x):
        t, z, y, w = x
        n = t+z
        m = z-t
        return n % L, (m+L*(n//L)) % (2*L), y, w

    def advance(c, i):
        n, m, y, w = c
        if i >= 2:
            return shift(c, i)
        return (n+1) % L, (m+2*i-1 + (L if n == L-1 else 0)) % (2*L), y, w

    seen = {coords(x) for x in vertices}
    assert len(seen) == len(vertices)
    assert all((v[0]-v[1]) % 2 == 0 for v in seen)
    rng = Random(L*1000+P)
    links = {(x, i): rng.choice((-1, 1)) for x in vertices for i in range(4)}
    types = [0]*3
    for x in vertices:
        for i in range(4):
            assert advance(coords(x), i) == coords(shift(x, i))
            for j in range(i+1, 4):
                types[(i < 2)+(j < 2)] += 1
                if (i, j) == (0, 1):
                    # Split into the opposite triangular paths through
                    # the lower and upper adjacent layers over Z/2.
                    g = links[x, i]*links[x, j]
                    h = links[shift(x, i), j]*links[shift(x, j), i]
                    r = F(3, 5)
                    assert sum((1+r*g*u)*(1+r*h*u) for u in (1, -1))/2 == 1+r*r*g*h
    assert types == [len(vertices), 4*len(vertices), len(vertices)]
    return len(vertices)


def periods():
    count = 0
    for Q, k, b, p in product((7, 9, 15, 27), (3, 5, 7, 9), (3, 5, 11), range(1, 8)):
        P = 4*p*Q*k*b
        L = P//Q
        A = L//(2*k)
        assert L == 2*k*A
        scale = 2*F(L, P)/P
        assert scale*(L//2) == F(L*L, P*P)
        for shifted in range(max(1, (A+3)//4), A//2+1):
            # (s,A),(0,2L) -> (s,A),(m s,0) at m=2L/A
            m = 2*L//A
            assert (m*shifted, m*A-2*L) == (m*shifted, 0)
            assert 2*L*shifted == m*shifted*A
        for d in range(1, A-A//b+1):
            w = F(d, A-A//b)
            assert w <= F(3*d, 2*A)
            assert (1-w)*A+w*(A//b) == A-d
            assert k*(A-d)+k*d == L//2
            count += 1
    return count


if __name__ == "__main__":
    print("axis and omitted-shift traces",
          [nearest_neighbor(n, b) for n, b in [(4, 2), (4, 3), (6, 2)]])
    print("Wilson vertices", sum(layers(L, P) for L, P in ((4, 4), (6, 4), (8, 5))))
    print("nested coefficients", periods())
