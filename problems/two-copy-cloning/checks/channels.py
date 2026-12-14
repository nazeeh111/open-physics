#!/usr/bin/env python3
"""A complex example for the CPTP-to-unitary reduction in Cloning.Channels.

The referee and two input spaces have dimensions 4, 3 and 2. Stack two
Kraus matrices for Alice, three for Bob. Keep the common denominator
24 * 8 * 12 outside the output density and use Gaussian integers throughout.
The example was supplied during an independent Codex review of the reduction.
"""

from fractions import Fraction
from itertools import product
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Run without -O.")


class G(NamedTuple):
    a: int
    b: int = 0

    def bar(self):
        return G(self.a, -self.b)

    def __add__(self, z):
        return G(self.a + z.a, self.b + z.b)

    def __mul__(self, z):
        return G(self.a*z.a - self.b*z.b, self.a*z.b + self.b*z.a)

    def mass(self):
        return self.a*self.a + self.b*self.b


ZERO = G(0)
BASIS = list(product(range(4), repeat=3))
ENV = list(product(range(2), range(3)))
INPUT = [
    {(0,0,0): G(1), (1,1,1): G(0,2), (2,2,1): G(1,1), (3,1,0): G(0,-1), (3,0,0): G(2)},
    {(0,1,1): G(1,-2), (1,0,1): G(1), (1,2,0): G(2), (3,2,1): G(1,1)},
]
SCALE = 24*8*12


def phase(t):
    return (G(1), G(0,1), G(-1), G(0,-1))[t % 4]


def alice(x, a, k, i):
    return phase(a*(a+1) + k*(a+2) + x*(a*a+2*a+3*k+k*a) + i*(a+k))


def bob(x, b, l, j):
    return phase(2*b + l*l*(b+1) + x*(b+2*l+l*b) + j*(b+2*l))


def units(op, x, n, m):
    # C[i,a,j,b] is the (a,b) entry of the image of |i><j|.
    cells = {
        (i,a,j,b): sum((op(x,a,k,i)*op(x,b,k,j).bar() for k in range(m)), ZERO)
        for i,a,j,b in product(range(n), range(4), range(n), range(4))
    }
    for i,j in product(range(n), repeat=2):
        assert sum((cells[i,a,j,a] for a in range(4)), ZERO) == G(4*m*int(i == j))
    return cells


def embed(psi):
    return {
        (r,a,b,k,l): sum((c*alice(0,a,k,i)*bob(0,b,l,j)
                          for (s,i,j),c in psi.items() if s == r), ZERO)
        for (r,a,b),(k,l) in product(BASIS, ENV)
    }


def tested(x, r, a, b):
    return r == (a & (3-x)) | (b & x)


def remaining(x, a, b):
    return (a & x) | (b & (3-x))


def trial(x, images):
    A, B = units(alice,x,3,2), units(bob,x,2,3)

    def response(z, r, a, b, k, l):
        # Two diagonal unitaries acting on a single fixed embedding.
        return z[r,a,b,k,l]*phase(x*(a*a+2*a+3*k+k*a))*phase(x*(b+2*l+l*b))

    def out(p, q, reverse=False):
        r,a,b = p
        s,c,d = q
        return sum((z*w.bar()*A[(j,a,i,c) if reverse else (i,a,j,c)]*B[h,b,f,d]
                    for psi in INPUT for (u,i,h),z in psi.items() if r == u
                    for (v,j,f),w in psi.items() if s == v), ZERO)

    D = {}
    for p,q in product(BASIS, repeat=2):
        D[p,q] = out(p,q)
        assert D[p,q] == sum((response(z,*p,k,l)*response(z,*q,k,l).bar()
                              for z in images for k,l in ENV), ZERO)
    assert sum((D[p,p] for p in BASIS), ZERO) == G(SCALE)
    groups = [[p for p in BASIS if tested(x,*p) and remaining(x,*p[1:]) == h]
              for h in range(4)]
    assert all(len(group) == 4 for group in groups)
    cells = [pair for group in groups for pair in product(group, repeat=2)]
    good = sum((D[t] for t in cells), ZERO)
    swapped = sum((out(*t, reverse=True) for t in cells), ZERO)
    direct = coherent = 0
    for z,group in product(images, groups):
        amps = [sum((response(z,*p,k,l) for p in group), ZERO) for k,l in ENV]
        direct += sum(c.mass() for c in amps)
        coherent += sum(amps, ZERO).mass()
    assert good == G(direct) and swapped.b == 0
    return tuple(Fraction(h, 4*SCALE) for h in (direct, swapped.a, coherent))


def main():
    marginal = [sum(c.mass() for psi in INPUT for (r,i,j),c in psi.items() if r == t)
                for t in range(4)]
    assert marginal == [6,9,2,7] and sum(marginal) == 24
    images = list(map(embed, INPUT))
    scores = [trial(x, images) for x in range(4)]
    assert [v[0] for v in scores] == [Fraction(1,16), Fraction(7,128),
                                      Fraction(11,192), Fraction(17,288)]
    mean = [sum(h)/4 for h in zip(*scores)]
    assert mean == [Fraction(269,4608), Fraction(319,4608), Fraction(23,288)]
    print("All 16,384 output entries match. Mean score", mean[0])
    print("Reversed input indices", mean[1], "and coherent private sum", mean[2])


if __name__ == "__main__":
    main()
