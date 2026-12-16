"""Independent exact controls for the Wilson-pressure calculation.

Run with CPython and enabled assertions. Finite algebra only. The lattice
test uses direct products of SU(2) unit quaternions and a finite Green
kernel, bypassing the BCH and gauge-star implementations in the paper.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


def quartic(z, w):
    """Mean quartic coefficient in 1 minus a product's scalar component."""
    # Signed quaternion entries with per-color covariance C.
    def c(i, j):
        return z if i == j else -w if abs(i-j) == 2 else Q(0)

    def d(i, j, k, l):
        # E[(x_i . x_j) (x_k . x_l)]
        return 9*c(i,j)*c(k,l) + 3*(c(i,k)*c(j,l) + c(i,l)*c(j,k))

    # Product of the four cosines and terms with two sine factors
    # (sin r)/r = 1 - r^2/6 + O(r^4), with assigned orientations.
    u = -sum(d(i,i,i,i) for i in range(4))/24
    for i, j in combinations(range(4), 2):
        u -= d(i,i,j,j)/4
        u -= sum(d(i,j,k,k)/(6 if k in (i,j) else 2) for k in range(4))
    u -= d(0,1,2,3) - d(0,2,1,3) + d(0,3,1,2)
    l = z-w
    bracket = (3*z*z-w*w)/4 - l*(z+2*w/3)
    assert u == 24*bracket - 15*(4*l)**2/24
    if w and l:
        assert u != 24*bracket - 15*(4*l)**2/24 + 24*l*w/3
    return u


def det(a):
    return sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3] -
                        a[1][(i+2)%3]*a[2][(i+1)%3]) for i in range(3))


def symbols(n):
    return {2: [0,4], 3: [0,3,3], 4: [0,2,4,2], 6: [0,1,3,4,3,1]}[n]


def periodic(n):
    m = symbols(n)
    kset = list(product(range(n), repeat=4))
    # Fourier inversion is rational by coordinate sign symmetry.
    @cache
    def green(x):
        return sum(Q(prod(2-m[i*j % n] for i,j in zip(x,k)),
                     16*n**4*sum(m[j] for j in k)) for k in kset[1:])

    def g(x):
        return green(tuple(sorted(min(i%n, -i%n) for i in x)))

    def shift(x, i, t):
        return tuple(u+(t if j == i else 0) for j,u in enumerate(x))

    z, w = g((0,)*4), g((1,0,0,0))
    assert 8*(z-w) == 1-Q(1,n**4)
    quartic(z, w)
    # For one plane the signed links have direction, offset index, sign.
    edges = [(0,None,1), (1,0,1), (0,1,-1), (1,None,-1)]
    triples = list(combinations(range(4),3))
    j1 = j2 = wj1 = wj2 = Q(0)
    for x in kset:
        def gram(a, b):
            i, s, eps = edges[a]
            j, t, eta = edges[b]
            return eps*eta*g(shift(shift(x,s,1),t,-1)) if i == j else Q(0)

        cov = [[gram(a,b) for b in range(4)] for a in range(4)]
        # Each cubic consists of four ordered determinant terms. Pair
        # every determinant against every other, without reducing to
        # ordered direction pairs. Other planes give a zero row or column.
        minor_sum = sum(det([[cov[a][b] for b in B] for a in A])
                        for A in triples for B in triples)
        wj2 += 6*6*minor_sum/2  # 6 planes, 6 independent color pairings
        for i in range(4):
            # A = S G D*, both parallel edges treated by their endpoints.
            aa = sum((-1)**t*g(shift(x,i,s-t)) for s,t in product((0,1), repeat=2))
            bb = sum((-1)**s*g(shift(x,i,s-t)) for s,t in product((0,1), repeat=2))
            wj1 += 3*g(x)*aa*bb
        p, q = g(shift(x,0,1)), g(shift(x,0,-1))
        r, s = g(shift(x,1,1)), g(shift(x,1,-1))
        j1 -= g(x)*(p-q)**2/2
        j2 += Q(3,2)*(g(x)**2-p*q)*(2*g(x)+r+s)
    assert wj1 == 24*j1 and wj2 == 24*j2 and wj2 > 0
    if n > 2:
        assert wj1 < 0
    print(f"period {n}^4: J1={j1}, J2={j2}")


def transport():
    # Paired harmonic cubics H=x^3-3xy^2, L=3x^2 y-y^3.
    def grad(a,b):
        return [{(2,0):3*a,(0,2):-3*a,(1,1):6*b},
                {(1,1):-6*a,(2,0):3*b,(0,2):-3*b}]

    @cache
    def centered(u,v,t):
        # Joint Gaussian moment of B_t^u and B_1^v in one coordinate.
        if u < 0 or v < 0:
            return Q(0)
        if u:
            return t*((u-1)*centered(u-2,v,t)+v*centered(u-1,v-1,t))
        if v:
            return (v-1)*centered(0,v-2,t)
        return Q(1)

    def inner(A,B,t):
        return sum(x*y*centered(i,p,t)*centered(j,q,t)
                   for a,b in zip(A,B) for (i,j),x in a.items()
                   for (p,q),y in b.items())

    A, B = grad(2,-3), grad(-5,7)
    cov = 24*(2*(-5)-3*7)
    bad = [{(2,0):3},{}]
    for k in range(1,29):
        times = [Q(i,k) for i in range(k+1)]
        assert sum(inner(A,B,t) for t in times[1:])/k == cov*Q((k+1)*(2*k+1),2*k*k)
        assert sum(inner(A,B,t) for t in times[:-1])/k == cov*Q((k-1)*(2*k-1),2*k*k)
        # x^3 has a nonzero first chaos projection.
        t_bad = Q(1,k+3)
        assert inner(bad,bad,t_bad) == 9*(t_bad+2*t_bad**2)
        assert inner(bad,bad,t_bad) != 3*15*t_bad**2
    print("56 exact transport sums and 28 nonharmonic controls passed")


def thermal():
    for n in (2,3,4,6):
        for j in range(1,97):
            x = Q(j,8)
            a = sum(1/(x+u) for u in symbols(n))/n
            assert x*(x+4)*a*a > 1
    print("384 positive thermal resolvent corrections passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for i in range(1,13):
        for j in range(-i+1,i):
            quartic(Q(i,13),Q(j,13))
    print("144 local quaternion quartics passed")
    for n in (2,3,4,6):
        periodic(n)
    transport()
    thermal()

