#!/usr/bin/env python3
"""Exact SU(2) controls on a periodic cube for uniform-ground."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

rng = Random(8937)
identity = (1, 0, 0, 0)
zero = (0, 0, 0, 0)


def multiply(q, p):
    a, b, c, d = q
    e, f, g, h = p
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inverse(q):
    a, b, c, d = q
    return a, -b, -c, -d


def ad(q, p):
    return multiply(multiply(q, p), inverse(q))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def norm2(a):
    return sum(x*x for x in a)


L = 3
sites = list(product(range(L), repeat=3))
axes = range(3)
pairs = list(combinations(axes, 2))
basis = [tuple(int(i == j) for j in range(4)) for i in (1, 2, 3)]


def shift(x, i, sign=1):
    return x[:i] + ((x[i]+sign) % L,) + x[i+1:]


def curvature(step):
    # Arbitrary noncommuting Pythagorean quaternions, approaching a flat chart.
    values = []
    for i in axes:
        q = [Q(step**2-1, step**2+1), 0, 0, 0]
        q[i+1] = Q(2*step, step**2+1)
        values.extend([tuple(q), inverse(q)])
    u = {(x, i): rng.choice(values) for x in sites for i in axes}
    a = [{x: (0,) + tuple(rng.randrange(-3, 4) for _ in axes)
          for x in sites} for _ in axes]

    def apply(i, f, x, back=False):
        y = shift(x, i, -1 if back else 1)
        return ad(inverse(u[y, i]) if back else u[x, i], f[y])

    def diff(i, f, x, back=False):
        return sub(apply(i, f, x, back), f[x])

    def face(i, j, x):
        q = multiply(u[x, i], u[shift(x, i), j])
        r = multiply(u[x, j], u[shift(x, j), i])
        return multiply(q, inverse(r))

    errors = cross = wrong = 0
    for i, j in pairs:
        for x in sites:
            q = face(i, j, x)
            b = add(a[i][x], apply(i, a[j], x))
            c = add(a[j][x], apply(j, a[i], x))
            derivative = sub(multiply(b, q), multiply(q, c))
            flat = sub(b, c)
            assert norm2(sub(derivative, flat)) <= (
                2*norm2(sub(q, identity))*(norm2(b)+norm2(c)))
            errors += 1

    def curl(i, j):
        return {x: sub(diff(i, a[j], x), diff(j, a[i], x)) for x in sites}

    div = {}
    for x in sites:
        val = zero
        for i in axes:
            val = add(val, diff(i, a[i], x, True))
        div[x] = val
    for i in axes:
        curls = {j: curl(j, i) for j in axes if j != i}
        for x in sites:
            lhs = diff(i, div, x)
            lap = zero
            total = zero
            for j in axes:
                for back in (True, False):
                    lap = sub(lap, diff(j, a[i], x, back))
                if i == j:
                    continue
                lhs = add(lhs, diff(j, curls[j], x, True))
                y = shift(x, j, -1)
                q1 = multiply(u[x, i], inverse(u[shift(y, i), j]))
                q2 = multiply(inverse(u[y, j]), u[y, i])
                w = a[j][shift(y, i)]
                comm = sub(ad(q1, w), ad(q2, w))
                assert norm2(comm) <= 4*norm2(sub(face(j, i, y), identity))*norm2(w)
                total = add(total, comm)
            assert lhs == add(lap, total)
            wrong += lhs != sub(lap, total)
            cross += 1
    return errors, cross, wrong


def walk():
    # The binary tetrahedral group gives exact signed-permutation adjoints.
    values = list(product((-Q(1, 2), Q(1, 2)), repeat=4)) + basis + [identity]
    u = {(x, i): rng.choice(values) for x in sites for i in axes}
    transport = {}
    for x in sites:
        for i in axes:
            for sign in (-1, 1):
                y = shift(x, i, sign)
                q = u[x, i] if sign == 1 else inverse(u[y, i])
                images = [ad(q, b) for b in basis]
                transport[x, y] = [tuple(map(int, v[1:])) for v in images]
                assert all(sum(z*z for z in v) == 1 for v in transport[x, y])
    scalar = [0]*9
    vector = [0]*9
    for root in sites:
        for source in axes:
            a, b = {root: 1}, {(root, source): 1}
            for s in range(9):
                scalar[s] += a.get(root, 0)
                vector[s] += b.get((root, source), 0)
                na, nb = {}, {}
                for x, c in a.items():
                    for i, sign in product(axes, (-1, 1)):
                        y = shift(x, i, sign)
                        na[y] = na.get(y, 0)+c
                for (x, r), c in b.items():
                    for i, sign in product(axes, (-1, 1)):
                        y = shift(x, i, sign)
                        for j, f in enumerate(transport[x, y][r]):
                            if f:
                                nb[y, j] = nb.get((y, j), 0)+c*f
                a, b = na, nb
    assert all(abs(t) <= s for t, s in zip(vector, scalar))
    return scalar, vector


if __name__ == "__main__":
    print("chords, Hodge, wrong sign detected",
          tuple(map(sum, zip(*(curvature(k) for k in (2, 5, 64, 4096))))))
    print("scalar and vector adjacency traces", walk())
