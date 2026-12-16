#!/usr/bin/env python3
"""Exact real derivatives in the qubit example of retest.tex, Section 6.

Use the computational basis index 128*i + 64*j + 8*A + B. All vectors
stored here are multiplied by sqrt(8), including the derivatives. A dot
product therefore has an extra denominator 8. No packages are needed.
"""
from fractions import Fraction as Q
from itertools import product


def sparse(entries):
    return tuple(Q(entries.get(k, 0)) for k in range(256))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))/8


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def twice(x):
    return tuple(2*a for a in x)


def projectors():
    # Output addresses ordered by tested qubit, unused qubit, private bit.
    unit = tuple(range(8))
    swap = tuple((k % 2) + 2*(k//4) + 4*(k//2 % 2) for k in unit)
    W = (0, 1, 5, 3, 4, 2, 6, 7)
    SW = tuple(swap[i] for i in W)

    def gate(J, wire, party):
        def apply(x):
            y = [Q(0)]*256
            for h, c, u in product(range(2), range(8), range(4)):
                def addr(i):
                    r, s = (i, h) if wire == 0 else (h, i)
                    k = J[4*i+u]
                    a, b = (k, c) if party == 0 else (c, k)
                    return 128*r + 64*s + 8*a + b
                j, k = addr(0), addr(1)
                y[j] = y[k] = (x[j]+x[k])/2
            return tuple(y)
        return apply

    return gate(W, 0, 0), gate(SW, 1, 1), gate(swap, 1, 0), gate(unit, 0, 1)


def K(x):
    y = [Q(0)]*256
    for i in range(0, 256, 8):
        y[i+7], y[i+1] = x[i+1], -x[i+7]
    return tuple(y)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    P, T, M, U = projectors()
    I = range(2)
    a = sparse({128*i+64*j+8*(4*i+2*j+h)+7*h: 1 for i, j, h in product(I, repeat=3)})
    z = sparse({128*i+64*j+8*(7*h)+4*i+2*j+h: 1 for i, j, h in product(I, repeat=3)})
    p, l, r, t = twice(T(a)), twice(P(z)), twice(U(a)), twice(M(z))
    assert p == l == P(p) == T(l)
    assert r == t == M(r) == U(t)
    assert all(dot(x, x) == 1 for x in (a, z, p, l, r, t))

    def dT(x):
        return diff(K(T(x)), T(K(x)))

    dp = twice(dT(a))
    assert dp == sparse({9: 1, 76: 1, 89: -1, 169: 1, 236: 1, 249: -1})
    assert dT(l) == sparse({89: -1, 249: -1})
    assert P(dp) == sparse({9: Q(1, 2), 76: Q(1, 2), 89: -1,
                            145: Q(1, 2), 212: Q(1, 2), 249: -1})
    me = dot(dp, dp)/4
    v = diff(dp, P(dp))
    ne = (dot(v, v)+dot(dT(l), dT(l)))/4
    assert (me, ne) == (Q(3, 16), Q(5, 32))
    # Site and player exchange generate four terms with factor 2/4.
    dnu = (dot(P(dp), r)+dot(M(r), dp)+dot(dT(l), t))/2
    deta = (dot(P(dp), t)+dot(U(t), dp)+dot(dT(l), r))/2
    assert dnu == deta == Q(1, 32)
    assert dot(dp, t) == dot(dp, r) == 0
    print("Quadratic coefficients of m and n", me, ne)
    print("Slopes of eta-D and nu-q", deta, dnu)


if __name__ == "__main__":
    main()
