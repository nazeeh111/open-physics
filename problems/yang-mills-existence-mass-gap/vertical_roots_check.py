#!/usr/bin/env python3
"""Exact finite checks of vertical fields on an su(2) ideal, using integer adjoints.

The 24 determinant-one signed permutation matrices are adjoints of elements
of SU(2). Lie bracket normalization is the real vector cross product.
No sampling of a path space or numerical rank thresholds are involved.
"""

from itertools import combinations_with_replacement, permutations, product
from math import gcd


I = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
O = (0, 0, 0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    (a, b, c), (u, v, w) = x, y
    return (b*w-c*v, c*u-a*w, a*v-b*u)


def plus(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(x):
    return tuple(-a for a in x)


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def tr(a):
    return tuple(zip(*a))


def mul(a, b):
    return tr(tuple(mv(a, x) for x in tr(b)))


def rotations():
    for perm in permutations(I):
        for signs in product((-1, 1), repeat=3):
            rows = tuple(x if s == 1 else neg(x) for x, s in zip(perm, signs))
            if cross(rows[0], rows[1]) == rows[2]:
                yield rows


def inertia(m, loops):
    def row(i):
        base = tuple((m + 2*len(loops))*a for a in I[i])
        return plus(base, *(neg(q[i]) for a in loops for q in (a, tr(a))))
    return tuple(row(i) for i in range(3))


def cm(a, x, y):
    return plus(cross(x, mv(a, y)), neg(cross(y, mv(a, x))), neg(mv(a, cross(x, y))))


def rank(rows):
    pivots = {}
    for r in rows:
        for k in sorted(pivots):
            p = pivots[k]
            if r[k]:
                r = tuple(p[k]*a-r[k]*b for a, b in zip(r, p))
                den = gcd(*r) or 1
                r = tuple(a//den for a in r)
        for i, x in enumerate(r):
            if x:
                pivots[i] = r
                break
    return len(pivots)


def vertical_rank(a):
    pairs = list(zip(I, I[1:]+I[:1]))
    first = [cm(a, x, y) for x, y in pairs]
    fields = [x+neg(mv(a, x))+x for x in I]
    residual = [O+neg(cm(a, x, y))+neg(cross(x, y)) for x, y in pairs]
    higher = [O+neg(cross(z, w))+O for z in I for w in first]
    return rank(fields+residual+higher)


def main():
    group = tuple(rotations())
    assert len(group) == 24
    n_bracket = 0
    for m in (1, 2, 3):
        for k in range(3):
            for loops in combinations_with_replacement(group, k):
                a = inertia(m, loops)
                trace = sum(a[i][i] for i in range(3))
                contraction = 0
                norm2 = 0
                for x, y in product(I, repeat=2):
                    c = cm(a, x, y)
                    contraction += dot(c, cross(x, y))
                    norm2 += dot(c, c)
                assert contraction == 2*trace
                assert 3*norm2 >= 2*trace*trace
                assert vertical_rank(a) == 9
                n_bracket += 1
    assert vertical_rank(inertia(0, (I,))) == 6
    n_fields = 0
    for h, u, b in product(group, group, I):
        a = mv(h, b)
        # A single loop at v. Its two ends appear with opposite signs.
        loop = mul(mul(h, u), tr(h))
        got = plus(neg(a), mv(tr(loop), a), mv(loop, a), neg(a))
        expected = neg(mv(h, mv(inertia(0, (u,)), b)))
        assert got == expected
        # Outgoing and incoming nonloops give frozen neighbor increments.
        outgoing = mul(h, u)
        incoming = mul(u, tr(h))
        assert mv(tr(outgoing), a) == mv(tr(u), b)
        assert mv(incoming, a) == mv(u, b)
        n_fields += 1
    # Four nonloop edges to one neighbor can have A=0. The endpoint
    # method must not require inversion of the combined neighbor map.
    diagonal = [r for r in group if all(r[i][i] for i in range(3))]
    assert all(plus(*(mv(r, b) for r in diagonal)) == O for b in I)
    assert vertical_rank(inertia(4, ())) == 9
    # In spin n/2 the third generator has eigenvalues i*k/2.
    for n in range(1, 129):
        assert 3*sum(k*k for k in range(-n, n+1, 2)) == (n+1)*n*(n+2)
    print(f"PASS {n_bracket} exact rank-nine and adjoint Casimir checks")
    print(f"PASS {n_fields} moving-base loop and two orientation checks")
    print("PASS zero combined neighbor map, rank-six missing-edge countertest")
    print("PASS 128 exact SU(2) weight-variance identities")


if __name__ == "__main__":
    main()
