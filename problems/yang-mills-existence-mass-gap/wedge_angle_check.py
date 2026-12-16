#!/usr/bin/env python3
"""Finite controls for wedge-angle.tex, Python 3.10+ standard library.

Default tests are exact rational identities and inequalities. Pass
--illustrate to add midpoint-quadrature approximations of the universal
kernel norm. Those floating-point values have no role in the proof.
No test here asserts a Yang--Mills gap or a reconstruction theorem.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod


def cauchy_solve(nodes, right):
    """Independent rational Gaussian elimination with a real right side."""
    n = len(nodes)
    rows = [[1/(x+y) for y in nodes]+[z] for x, z in zip(nodes, right)]
    for k in range(n):
        f = rows[k][k]
        assert f
        rows[k] = [v/f for v in rows[k]]
        for j in range(n):
            if j == k:
                continue
            u = rows[j][k]
            rows[j] = [v-u*w for v, w in zip(rows[j], rows[k])]
    return [row[-1] for row in rows]


def heat():
    count = 0
    for n, p, t in product(range(1, 9), (1, 4, 11, 26), (-7, 0, 3)):
        delta = Q(1, 2)
        nodes = [Q(2*j+1)-delta for j in range(n)]
        u = p - delta
        den = [(x+u)**2+t*t for x in nodes]
        rhs_r = [(x+u)/d for x, d in zip(nodes, den)]
        rhs_i = [-t/d for d in den]
        real = cauchy_solve(nodes, rhs_r)
        imag = cauchy_solve(nodes, rhs_i)
        residual = 1/(2*u)-sum(r*h+s*k for r, h, s, k in
                               zip(real, rhs_r, imag, rhs_i))
        claim = prod(((u-x)**2+t*t)/d for x, d in zip(nodes, den))/(2*u)
        assert residual == claim and residual >= 0
        for j in range(n):
            x = nodes[j]
            cremer = prod(((u-y)**2+t*t)/(x-y)**2
                           for y in nodes if y != x)
            cremer *= prod((x+y)**2/d for y, d in zip(nodes, den))
            assert cremer == real[j]**2 + imag[j]**2
        if not t:
            # E=log(k), so all exponentials in the uniform bound are rational.
            for k in (1, 2, 5, 19, 1000):
                gap = Q(1, k**p)-sum(Q(p, int(x+delta))*r / k**int(x+delta)
                                    for r, x in zip(real, nodes))
                assert gap*gap <= p*p*residual/(2*delta)
        count += 1
    return count


def geometry():
    """Use rational half-angle tangents, allowing timelike velocities."""
    count = 0
    for a, j, k in product(range(1, 28), range(13), range(-14, 15)):
        t = Q(a, 27)
        s = t*Q(j, 48)  # exp(-|theta_n|) <= tan(alpha/2)/4
        c, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        v1, v2 = (1-s*s)/(1+s*s), 2*s/(1+s*s)*Q(k, 14)
        assert v1*v1+v2*v2 <= 1
        mv = abs(c*v1+b*v2)
        second = (1-mv)/(1+mv)
        assert t*t/16 <= second <= 16*t*t
        count += 1
    return count


def midpoint():
    """Pairing of rapidity Fourier frequencies k and -k."""
    count = 0
    for a, b in product(range(1, 100), range(1, 60)):
        t = Q(a, b)  # exp(pi*k/2)
        cost = (t*t+t**-2)/2
        defect = ((t-1)**2+(1/t-1)**2)/2
        assert 0 <= defect <= cost-1
        assert cost >= 1 and ((cost == 1) == (t == 1))
        count += 1
    return count


@lru_cache(None)
def partition(p, q, blocks, r):
    """Coefficient of the falling factorial (n)_blocks in the sum moment.

    Each independent copy consists of two random fair signs of covariance r.
    A block records all factors from one copy, using the first letter as pivot.
    """
    if not p+q or blocks <= 0:
        return Q(int(p+q == 0 and blocks == 0))
    if not p:
        return partition(q, 0, blocks, r)
    total = Q(0)
    for i in range(1, p+1):
        for j in range(q+1):
            if (i+j) % 2:
                continue
            mu = r if i % 2 else 1
            total += (comb(p-1, i-1)*comb(q, j)*mu
                      * partition(p-i, q-j, blocks-1, r))
    return total


@lru_cache(None)
def gaussian(p, q, r):
    if p < 0 or q < 0:
        return Q(0)
    if p+q == 0:
        return Q(1)
    if not p:
        return gaussian(q, 0, r)
    return (p-1)*gaussian(p-2, q, r) + q*r*gaussian(p-1, q-1, r)


@lru_cache(None)
def hermite(n):
    return tuple((n-2*j, (-1)**j*factorial(n) //
                  (2**j*factorial(j)*factorial(n-2*j)))
                 for j in range(n//2+1))


def moments():
    count = 0
    for r, p, q in product((Q(-1, 4), Q(0), Q(2, 3), Q(999, 1000), Q(1)),
                            range(10), range(10)):
        h = (p+q)//2
        g = gaussian(p, q, r)
        assert partition(p, q, h, r) == g
        assert partition(p, q, h+1, r) == 0
        # At exact correlation one the limiting pair has the same moments
        # as one Gaussian. Distinguish it from an independent pair.
        if r == 1:
            assert g == gaussian(p+q, 0, r)
        hv = sum(a*b*gaussian(i, j, r) for i, a in hermite(p)
                 for j, b in hermite(q))
        assert hv == (factorial(p)*r**p if p == q else 0)
        count += 1
    return count


def slit_shift():
    """Exact cut-plane sign, joint shift and multiplicity controls."""
    count = 0
    for x, y, L in product(range(-13, 14), range(-7, 8), (1, 2, 5)):
        # After squaring, Re sqrt(L^2-z^2) >= |Im z| follows from this.
        radicand = (L*L-x*x+y*y)**2 + (2*x*y)**2
        rhs = x*x+y*y-L*L
        assert radicand - rhs*rhs == 4*L*L*y*y
        count += 1
    for n in range(1, 6):
        for b, mass, hyp in ((3,4,5), (4,3,5), (5,12,13)):
            L = b+hyp
            assert L*L-2*b*L == mass*mass
            # Enlarge the low set to a box, each energy in (0,b].
            # At integer spacing the overlap has cardinality at most b.
            for sign in (-1, 1):
                overlaps = {}
                for energies in product(range(1, b+1), repeat=n):
                    for u in range(L, L+2*b):
                        high = tuple(u+sign*e for e in energies)
                        assert min(high)**2-b*b >= mass*mass
                        overlaps[high] = overlaps.get(high, 0)+1
                assert max(overlaps.values()) == b
                count += 1
            # Costs with kappa > 1 cannot be bounded by kappa.
            for kappa in (Q(1,2), Q(1), Q(7,6)):
                assert (kappa**n <= kappa) == (n == 1 or kappa <= 1)
                count += 1
    return count


def positive(matrix):
    """Sylvester test by Schur complements, no column permutations."""
    while matrix:
        p = matrix[0][0]
        if p <= 0:
            return False
        matrix = [[x-row[0]*y/p for x,y in zip(row[1:],matrix[0][1:])]
                  for row in matrix[1:]]
    return True


def charges():
    count = 0
    # Gaussian pairings of two almost orthogonal lists with a common
    # additional direction of amplitude 2^-i outside the mass interval.
    for n, c in product(range(1, 16), (Q(-1), Q(-1,3), Q(1,4), Q(1))):
        def entry(i,j):
            e = Q(1, 2**(i+j+2))
            d = int(i == j)
            aa, bb, ab = d+e, d+e, c*d-e
            return aa*bb+ab*ab
        assert positive([[8*Q(i==j)-entry(i,j) for j in range(n)]
                         for i in range(n)])
        # Coincident interval and all pairs identical give two pairings
        # each of rank one, with combined largest eigenvalue 2n.
        assert positive([[8*Q(i==j)-2 for j in range(n)]
                         for i in range(n)]) == (n < 4)
        count += 1
    for m in range(15):
        for k in range(1, 21):
            # On-shell rational spatial momentum q in direction 2.
            E = Q(k*k+m*m, 2*k)
            q = Q(k*k-m*m, 2*k)
            assert E*E-q*q == m*m
            # Equal momenta and opposite momenta in the mixed and
            # pair-creation kernels, including the shell denominator.
            assert -(E*q + q*E)/(2*E) == -q
            assert E*(-q)+q*E == 0
            count += 1
    # Off-diagonal spin-two projection is 1/2. After removing pi^-2
    # and the threshold factor the coefficient is exactly 1/960.
    assert Q(1,16)*Q(1,15)*Q(1,16)*2/Q(1,2) == Q(1,960)
    return count+1



def norm_midpoint(z, step):
    from math import ceil, cosh, exp, log, pi, sqrt
    # Divide out exp(-z) and restrict the even kernel to the nonnegative axis.
    size = ceil((max(0, -log(z))+6)/step)
    x = [(i+.5)*step for i in range(size)]
    b = [exp(-z*(cosh(t)-1)/2) for t in x]
    rows = [[step*v*w/(2*pi)*(1/cosh((t-u)/2)+1/cosh((t+u)/2))
             for u, w in zip(x, b)] for t, v in zip(x, b)]
    h = b[:]
    top = 0.0
    for _ in range(1000):
        y = [sum(a*c for a, c in zip(row, h)) for row in rows]
        val = sqrt(sum(v*v for v in y))
        h = [v/val for v in y]
        if abs(val-top) < 1e-14:
            break
        top = val
    return val*exp(-z)


def illustration():
    from math import exp, log, pi, sqrt
    print("Numerical illustration only. z, two mesh estimates, scaled quantity")
    print("Scaled limits: pi^4/8 at zero and 1 at infinity")
    for z in (1e-15, 1e-8, 1e-3, .1, 2., 10., 50.):
        h = .24/max(1, sqrt(z))
        a, b = norm_midpoint(z, h), norm_midpoint(z, h/2)
        scaled = (log(z)**2*(1-b) if z < 1
                  else sqrt(2*pi*z)*exp(z)*b)
        print(f"{z:.1e} {a:.11g} {b:.11g} {scaled:.8g}")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--illustrate", action="store_true")
    args = ap.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active.")
    for name, check in (("heat interpolation", heat),
                        ("tilted rapidities", geometry),
                        ("midpoint deficit", midpoint),
                        ("joint energy shifts", slit_shift),
                        ("charge and stress", charges),
                        ("copy partitions and Hermite products", moments)):
        print(f"{name}: {check()} exact cases", flush=True)
    if args.illustrate:
        illustration()

