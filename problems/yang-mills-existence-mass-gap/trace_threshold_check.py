"""Exact controls for trace-threshold.tex, using rational arithmetic.

The model acts on a real interval with S=h^2, Z=h^2*d/dh+h and
C=(d/dh) h (d/dh). The tests vanish to high order at both ends.
These are finite checks of identities and constants, not Wightman inputs.
"""
from fractions import Fraction as Q
from itertools import product


def clean(p):
    return {i: v for i, v in p.items() if v}


def prod(p, q):
    z = {}
    for i, a in p.items():
        for j, b in q.items():
            z[i+j] = z.get(i+j, 0) + a*b
    return clean(z)


def power(p, n):
    z = {0: Q(1)}
    for _ in range(n):
        z = prod(z, p)
    return z


def sub(p, q):
    return clean({i: p.get(i, 0)-q.get(i, 0) for i in set(p) | set(q)})


def h(p, n=1, c=1):
    return clean({i+n: c*x for i, x in p.items()})


def z(p):
    return clean({i+1: (i+1)*x for i, x in p.items()})


def c(p):
    return clean({i-1: i*i*x for i, x in p.items()})


def dot(p, q, e):
    return sum(v*((2*e)**(i+1)-e**(i+1))/(i+1)
               for i, v in prod(p, q).items())


def exercise():
    total = 0
    for j, n in product(range(8), range(1, 11)):
        x = {j: Q(1)}
        assert sub(z(h(x)), h(z(x))) == h(x, 2)
        assert sub(z(h(x, 2*n)), h(z(x), 2*n)) == h(x, 2*n+1, 2*n)
        lhs = sub(c(h(x, 2*n)), h(c(x), 2*n))
        rhs = sub(h(z(x), 2*n-2, 4*n), h(x, 2*n-1, -4*n*(n-1)))
        assert lhs == rhs
        total += 3
    weighted = 0
    for e, j, n in product([Q(1, 100), Q(1, 3), Q(1), Q(5)], range(4), [6, 7, 9]):
        x = h(power({2: -1, 1: 3*e, 0: -2*e*e}, n), j)
        y = sub(z(x), c(x))
        assert dot(z(x), y, e) == -dot(x, z(y), e)
        assert dot(c(x), y, e) == dot(x, c(y), e)
        assert dot(x, h(x, 3), e) == -dot(z(x), h(x, 2), e)
        zz = dot(z(x), z(x), e)
        assert 4*zz == dot(c(z(x)), h(x, 2), e) - dot(z(x), h(c(x), 2), e)
        assert 0 < dot(x, h(x, 2), e) <= 4*zz
        # Compare after squaring; if the left residual is positive,
        # a second squaring tests the two square roots exactly.
        a, b = z(c(z(x))), z(c(x))
        aa, bb = dot(a, a, e), dot(b, b, e)
        factor = (2*e)**2*max(1/e, 1/(e*e))/4
        residual = zz/(factor**2) - aa - bb
        assert residual <= 0 or residual**2 <= 4*aa*bb
        weighted += 1
    return total, weighted


def kinematics():
    n = 0
    for x in product(range(-3, 4), repeat=3):
        p = sum(i*i for i in x)
        m = [[u*v for u in x] for v in x]
        trace = sum(m[i][i] for i in range(3))
        traceless = sum((m[i][j]-Q(trace, 3)*(i == j))**2
                        for i, j in product(range(3), repeat=2))
        assert trace**2 == p**2 and traceless == Q(2, 3)*p**2
        # Two massless external waves. Drop the 1/(4*pi^2) in G.
        u, v, _ = x
        diff = Q((u+v)**2-(u-v)**2, 2)
        assert diff == 2*u*v
        # G''-G'/r has leading coefficient 8. The prefactor is -4.
        assert -4*(2*3+2)*diff == -64*u*v
        n += 1
    return n


def intervals():
    for j in range(1, 140):
        b = Q(2, 4**j)
        assert Q(1, 4**j) < b
        assert Q(2, 4**(2*j)) < b*b
        assert Q(4, 4**j) > b
        # alpha=1: lower bound for the weighted tail from this interval.
        assert Q(1, 8**j)/b**2 == Q(2**j, 4)
    return 139


if __name__ == "__main__":
    print("Commutators and weighted recursions", exercise())
    print("Polarizations and shear coefficients", kinematics())
    print("Open intervals", intervals())

