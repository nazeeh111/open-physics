#!/usr/bin/env python3
"""Exact stress-polarization, Wick contraction and commutator checks.

These test finite algebra in stress-triangles and null-spectrum. No sampling
of a continuum Yang--Mills law is used. Scalar powers of pi are removed as
indicated below. Standard library only.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def transpose(matrix):
    return list(zip(*matrix))


def mul(left, *rest):
    for other in rest:
        left = [[sum(a*b for a, b in zip(row, col))
                 for col in transpose(other)] for row in left]
    return left


def minus(a, b):
    return [[x-y for x, y in zip(row, col)] for row, col in zip(a, b)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def commutator(a, b):
    return minus(mul(a, b), mul(b, a))


def split(a, up):
    return [[x*int(i > j if up else i < j) for j, x in enumerate(row)]
            for i, row in enumerate(a)]


def commutation_test():
    """Check the energy ordered six-term expansion by integer arithmetic."""
    rng = Random(608)
    count = 0
    active = [0]*6
    for size in range(3, 7):
        for _ in range(4):
            words = [[[rng.randrange(-8, 9)*(i != j) for j in range(size)]
                      for i in range(size)] for _ in range(4)]
            for signs in product((0, 1), repeat=4):
                a, b, c, d = (transpose(u) if sign else u
                              for u, sign in zip(words, signs))
                am, bm, cm = [split(x, False) for x in (a, b, c)]
                cp, dp = split(c, True), split(d, True)
                k, j, m = (commutator(am, x) for x in (b, c, d))
                pieces = [
                    commutator(commutator(k, cp), dp),
                    mul(k, commutator(cm, d)),
                    commutator(commutator(bm, j), dp),
                    mul(j, commutator(bm, d)),
                    mul(commutator(bm, c), m),
                    commutator(cm, commutator(bm, m)),
                ]
                terms = [x[0][0] for x in pieces]
                if sum(terms) != mul(a, b, c, d)[0][0]:
                    raise ArithmeticError("commutator expansion")
                for i, term in enumerate(terms):
                    active[i] += int(term != 0)
                count += 1
    assert min(active) > 0
    print("Integer commutator identities", count, "active terms", active)


def boosts():
    directions = [[Q(n, den) for n in vec] for den, vec in [
        (1, (1,0,0)), (3, (2,2,1)), (5, (-4,0,3)), (3, (-1,-2,2))]]
    cases = 0
    for direction, t, mass in product(directions, (Q(0),Q(1,7),Q(1,2),Q(3,4),Q(7,8)),
                                       (Q(1), Q(1,19), Q(11,3))):
        ch, sh = (1+t*t)/(1-t*t), 2*t/(1-t*t)
        assert ch**2-sh**2 == 1
        # Each column of u is a boosted spatial vector. Covariant and
        # contravariant signs differ in the mixed block only.
        u = [[sh*x for x in direction]]
        u += [[int(i == j)+(ch-1)*x*y for j, y in enumerate(direction)]
              for i, x in enumerate(direction)]
        p = [mass*sh*x for x in direction]
        psq = sum(x*x for x in p)
        s = mass**2
        # Scalar functional U0, spatial form and total Frobenius weight.
        def evaluate(a):
            v = mul(u, a, transpose(u))
            theta = v[0][0]-sum(v[i][i] for i in range(1, 4))
            first = s*v[0][0]+psq*theta/3
            second = -psq*v[0][0]+psq*theta/3+sum(
                p[i]*v[i+1][j+1]*p[j] for i in range(3) for j in range(3))
            assert first == second
            return first, sum(x*x for row in v for x in row)
        scalar, sc = evaluate([[int(i == j) for j in range(3)] for i in range(3)])
        assert scalar == 0
        total = charge = 0
        for i in range(3):
            for j in range(i+1):
                a = [[0]*3 for _ in range(3)]
                a[i][j] = a[j][i] = 1
                v, z = evaluate(a)
                factor = Q(1) if i == j else Q(1, 2)
                charge += factor*v**2
                total += factor*z
        assert charge == Q(2, 3)*psq**2
        v = psq/s
        assert sc/3 == 1+Q(4,3)*v+Q(4,3)*v*v
        assert total-sc/3 == 5+Q(20,3)*v+Q(8,3)*v*v
        cases += 1
    print("Exact boosts of spin zero, spin two, and the charge", cases)


def free_scalar():
    # Covariance of derivatives in four Euclidean dimensions, multiplied by pi^2.
    def cov(x):
        s = sum(a*a for a in x)
        return [[Q(int(i == j), 2*s*s)-Q(2*x[i]*x[j], s**3)
                 for j in range(4)] for i in range(4)]

    def tensor(i, j):
        return [[Q(int(a==i and b==j)+int(a==j and b==i)-int(i==j and a==b), 2)
                 for b in range(4)] for a in range(4)]

    for r, x in ((1,0), (2,1), (5,12), (1,1000), (7,2)):
        q = Q(r,2)
        d2 = q*q+x*x
        a, b, c = cov((q,x,0,0)), cov((q,-x,0,0)), cov((r,0,0,0))
        middle = tensor(0,0)
        pair = triple = 0
        for i,j in product(range(4), repeat=2):
            v = tensor(i,j)
            sign = (-1)**(int(i==0)+int(j==0))
            pair += 2*sign*trace(mul(v,c,v,c))
            triple += 8*sign*trace(mul(v,a,middle,b,v,c))
        assert pair == Q(12, r**8)
        assert abs(triple) == (43+8*q*q/d2)/(2*r**4*d2**4)
    # Radial integral of (t^2+s)^(-k) on R^3 divided by pi^2
    # equals Gamma(k-3/2)/[sqrt(pi) Gamma(k)] * t^(3-2k).
    c3 = Q(1,4)
    c4 = c3*Q(3,2)/3
    c5 = c4*Q(5,2)/4
    assert c3/8 == Q(1,32) and c4*2**5 == 4 and c5/c4 == Q(5,8)
    assert (43+8*c5/c4)*4/2 == 96
    assert Q(96**2,12*(12*4)**2) == Q(1,3)
    for n in range(4, 13):
        # V_n in the massless scalar, pi^2 removed.
        beta = Q(1,n-3)-Q(2,n-2)+Q(1,n-1)
        assert beta/960 == Q(1,480*(n-1)*(n-2)*(n-3))
    print("Free scalar contractions 5, radial and normalization tests passed")


if __name__ == "__main__":
    boosts()
    free_scalar()
    commutation_test()

