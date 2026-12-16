"""Exact checks for 'A remote Wilson slice under independent heat on the links'.

The finite group tests check only the gauge cancellation and information
coefficients. They do not supply the Lie algebra estimate. The last
checks separately test the compact-group character orders and scales.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod, fsum, log, sin, cos, exp, sqrt


def cycle(signs, data, alpha):
    def prob(g):
        return prod(1+alpha*signs[i]*g[i]*data[i]*g[(i+1) % 4] for i in range(4))
    density = sum(prob(g) for g in product((-1,1), repeat=4))/16
    direct = prod(1+alpha*signs[i]*data[i] for i in range(4))
    assert density == 1+alpha**4*prod(signs)*prod(data)
    return density, density != direct


def hinge(q):
    # Every oriented grid edge cut between the two monotone paths is
    # crossed once, and the number of moves is the tail coordinate sum.
    count = 0
    for x in product(range(q), repeat=4):
        for d in range(4):
            if x[d] == q-1:
                continue
            path = [i for i, j in enumerate(x) for _ in range(j)]
            a = path+[d]
            moves = 0
            while len(a)-1-moves > 0 and a[-2-moves] > d:
                i = len(a)-1-moves
                a[i-1], a[i] = a[i], a[i-1]
                moves += 1
            assert moves == sum(x[d+1:]) and moves <= 3*q
            assert a == sorted(path+[d])
            count += 1
    return count


def scale(beta, mesh):
    lam = 1.7
    t = (4*log(1/mesh)-3*log(beta)+2*log(log(beta)))/(4*lam)
    a8 = exp(-4*lam*t)
    assert abs(a8/(mesh**4*beta**3/log(beta)**2)-1) < 1e-12
    assert abs((sqrt(beta)/log(beta))*exp(2*lam*t)*mesh**2*beta-1) < 1e-12
    assert abs(mesh**(-4)*a8*log(beta)/beta**3-1/log(beta)) < 1e-12


if __name__ == "__main__":
    cases = negative = 0
    for x,y,a in product(product((-1,1), repeat=4), product((-1,1), repeat=4),
                         (Q(1, 3), Q(1, 2), Q(2, 3))):
        p, bad = cycle(x, y, a)
        negative += bad
        cases += 1
    assert negative > 0
    character = 0
    for k in range(1, 18):
        t = 2**(-k)
        # The defining SU(2) character is cos t on a diagonal torus.
        # The imaginary U(1) character has a linear term at identity.
        assert .4*t*t < 1-cos(t) <= .501*t*t
        assert .9*t < sin(t) <= t
        character += 1
    scales = 0
    for beta, h in product((8, 32, 67, 100, 205),
                           (1e-6, 1e-9, 1e-15, 1e-22, 1e-38)):
        scale(beta, h)
        scales += 1
    assert 3*(Q(1, 2)-Q(7, 8)+Q(1, 64)) == Q(-69, 64)
    hinges = sum(hinge(q) for q in range(2, 8))
    print(cases, "orbit identities,", negative, "missed-gauge failures,", hinges,
          "coordinate tree moves,", character, "character orders,", scales, "mesh controls")
