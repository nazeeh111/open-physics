"""Finite algebra checks for common finite-subgroup observations.

The group used here is a discrete index-three example. Its positive
weights test only the activation and coset identities. No asymptotic
estimate is inferred from a finite subgroup calculation.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def multiply(*elements):
    a, b = 0, 0
    for c, d in elements:
        a, b = (a+(-1)**b*c) % 18, b ^ d
    return a, b


def inv(g):
    a, b = g
    return ((-1)**(1+b)*a % 18, b)


def face(row, f):
    i, j, k, l = f
    return multiply(row[i], row[j], inv(row[k]), inv(row[l]))


def cell(n):
    sites = list(product(*(range(m) for m in n)))
    number = {x: i for i, x in enumerate(sites)}

    def shifted(x, d):
        return tuple((a+(j == d)) % n[j] for j, a in enumerate(x))

    basis = {}
    for x in sites:
        for i, j in combinations(range(4), 2):
            row = 0
            for y, d in [(x, i), (x, j), (shifted(x, i), j), (shifted(x, j), i)]:
                row ^= 1 << (4*number[y]+d)
            while row:
                lead = row.bit_length()-1
                if lead not in basis:
                    basis[lead] = row
                    break
                row ^= basis[lead]
    assert 4*prod(n)-len(basis) == prod(n)+3


def weight(g):
    return F(1) if g == (0, 0) else F(1, 4)


def activation_test(seed):
    faces = ((0, 1, 2, 3), (4, 5, 6, 1))
    u = [((7*i+seed) % 18, ((seed+i)//3) % 2) for i in range(7)]
    r = [(3*((2*i+seed) % 3), (i+seed) % 2) for i in range(7)]
    c = [(9*((i+seed//2) % 2), 0) for i in range(7)]
    eta = [face(c, f) for f in faces]
    lifted = [multiply(a, b) for a, b in zip(u, r)]
    base = [weight(multiply(e, face(lifted, f))) for e, f in zip(eta, faces)]
    exact, expanded = 0, 0
    wrong = 0
    for bits in product((0, 1), repeat=7):
        g = [(a, 0) for a in bits]
        cand = [multiply(u[i], g[i], r[i], c[i]) for i in range(7)]
        raw = [multiply(u[i], g[i], r[i]) for i in range(7)]
        swapped = [multiply(u[i], r[i], g[i]) for i in range(7)]
        x = []
        penalty = F(1)
        for f, e, p in zip(faces, eta, base):
            v = face(cand, f)
            assert v == multiply(e, face(raw, f))
            wrong += v != multiply(e, face(swapped, f))
            d = sum(bits[i] for i in f)
            active = weight(v)*4**d/p-1
            assert 0 <= active <= 16**d-1
            x.append(active)
            penalty *= F(1, 4**d)
        exact += prod(weight(face(cand, f)) for f in faces)
        expanded += prod(base)*penalty*(1+x[0]+x[1]+x[0]*x[1])
    assert exact == expanded
    return wrong


if __name__ == "__main__":
    subgroup = {(3*i, j) for i, j in product(range(6), range(2))}
    assert multiply((1, 0), (0, 1), (-1, 0)) not in subgroup
    wrong = sum(activation_test(s) for s in range(12))
    assert wrong > 0
    cells = 0
    for n in product((2, 3), (2, 3), (2, 3), (2, 4, 6)):
        cell(n)
        cells += 1
    print(12*128*2, "lift tests,", wrong, "wrong multiplication orders detected,",
          cells, "finite torus cochain ranks")
