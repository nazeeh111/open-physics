#!/usr/bin/env python3
"""Exact finite controls for Spatial moments of a Wilson momentum density.

Run with python3 -ISB spatial_moments_check.py. This tests elementary
identities and examples. It does not test the infrared Wilson estimate,
prove convergence, or recheck the external construction.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def multiply_lists(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def differencing():
    # Polynomial coefficients in the single native spatial translation.
    count = 0
    for n in range(1, 10):
        forward = [-F(1, n)] + [0]*(n-1) + [F(1, n)]
        avg = [F(1, n)]*n
        assert multiply_lists([-1, 1], avg) == forward
        basis = [1]
        fine = [1]
        boxes = [1]
        for k in range(9):
            assert multiply_lists(fine, boxes) == basis
            assert sum(boxes) == 1 and min(boxes) >= 0
            assert sum(abs(x) for x in basis) == F(2, n)**k
            # Central second power is the autocorrelation of one list.
            squared = multiply_lists(basis, basis[::-1])
            for j in range(-k, k+1):
                sign = 1 if j % 2 == 0 else -1
                assert squared[(j+k)*n] == F(sign*comb(2*k, k+j), n**(2*k))
            if k:
                assert sum(squared) == 0
            assert sum(c*(i**k) for i, c in enumerate(basis)) == factorial(k)
            basis = multiply_lists(basis, forward)
            fine = multiply_lists(fine, [-1, 1])
            boxes = multiply_lists(boxes, avg)
            count += 1
    for K, r in product(range(1, 16), repeat=2):
        alpha = F(1, 128*r*(K+1))
        assert F(1, 8)-alpha*(4*r*(K+1)) == F(3, 32)
    print(f"{count} mesh difference identities and 225 exponent budgets.")


AXES = range(3)
PAIRS = tuple(product(AXES, repeat=2))


def squared_spin_two(a):
    # The orthogonal projector is symmetrization minus trace divided by 3.
    trace = sum(a[i, i] for i in AXES)
    return sum((a[i, j]+a[j, i])**2*F(1, 4) for i, j in PAIRS)-trace**2*F(1, 3)


def boost():
    vectors = [(1, 0, 0), (F(3, 5), F(4, 5), 0),
               (F(2, 7), -F(3, 7), F(6, 7)), (F(2, 3), F(2, 3), -F(1, 3))]
    triples = [(3, 4, 5), (4, 3, 5), (5, 12, 13), (20, 21, 29), (65, 72, 97)]
    trials = 0
    for n, (p, m, E) in product(vectors, triples):
        assert sum(x*x for x in n) == 1 and E**2 == p**2+m**2
        t = [F(p, m)*x for x in n]
        R = {(i, a): int(i == a)+(F(E, m)-1)*n[i]*n[a] for i, a in PAIRS}
        for a, b in PAIRS:
            assert sum(R[i, a]*R[i, b] for i in AXES)-t[a]*t[b] == int(a == b)
        T00 = {(a, b): t[a]*t[b] for a, b in PAIRS}
        assert squared_spin_two(T00) == F(2*p**4, 3*m**4)
        curl = 0
        for i, j in combinations(AXES, 2):
            A = {(a, b): p*t[a]*(n[i]*R[j, b]-n[j]*R[i, b])
                 for a, b in PAIRS}
            assert sum(A[i, i] for i in AXES) == 0
            assert p*n[i]*n[j]-p*n[j]*n[i] == 0
            curl += squared_spin_two(A)
        assert curl == F(p**4, m**2)
        trials += 1
    print(f"{trials} boosted traceless projectors with scalar and null checks.")


def shells():
    for k in range(41):
        # Angular integration via x = 2u-1 with u uniform on [0,1].
        angular = sum(F((-2)**i*comb(2*k, i), i+1) for i in range(2*k+1))
        assert angular == F(1, 2*k+1)
        # Integrate s(1-s)^(k+5/2) via y = sqrt(1-s).
        beta = F(2, 2*k+7)-F(2, 2*k+9)
        assert beta == F(4, (2*k+7)*(2*k+9))
        # Multiplying the radial moment by E^(2k) shifts the factorial.
        assert factorial(2*k+9) == factorial(9)*factorial(2*k)*comb(2*k+9, 9)
    for j in range(1, 30):
        x = F(j+8, 9)
        energy = x**2
        s = energy**2-x**2
        assert energy >= 1 and s >= 0
        assert (2*energy-1)**2 == 1+4*s
        assert 1/x-x/energy == 0
        assert -1/x**2-s/energy**3 < 0
    print("41 angular and beta integrals, 29 radial critical points.")


def weights():
    count = 0
    for den in range(1, 23):
        for num in range(1, den+1):
            z = F(num, den)
            for K in range(1, 26):
                m = min(K, den//num)
                exact = sum(k*k for k in range(1, m+1))
                assert exact == m*(m+1)*(2*m+1)//6
                assert m*z <= 1
                assert exact*24 >= min(K**3, z**-3)
                assert z*z/K*min(K**3, z**-3) == min((K*z)**2, 1/(K*z))
                count += 1
    # Abel identity on arbitrary nonnegative finite sequences and on a
    # sharp sequence whose k^(5/2)-weighted moment is exactly 1/k.
    for signal in (lambda k: F(1, k), lambda k: F((137*k+23) % 101, 37),
                   lambda k: F(1, 2**k)):
        V = A = prev = F(0)
        for k in range(1, 100):
            V += signal(k)
            A += k*signal(k)
            W = A/k
            assert V == W+prev
            prev += W/(k+1)
    print(f"{count} scale comparisons and 297 summation identities.")


def buffer_value(q, r, a, b, c):
    # The block matrix [[a,b],[b,c]] is symmetric. The heat is diag(1,q).
    x, y = a, b
    for j in range(2*r-1):
        x, y = a*x+b*q*y, b*x+c*q*y
    return x


def phases():
    cases = 0
    for r in range(1, 7):
        for a, b, c in ((2, 1, 3), (3, -1, 1), (1, 2, 5)):
            assert a*c-b*b > 0
            assert buffer_value(0, r, a, b, c) == a**(2*r)
            for j in range(8):
                q = F(1, 2**j)
                v = buffer_value(q, r, a, b, c)
                # Direct expansion in the 2r-1 intermediate transfer labels.
                matrix = ((a, b), (b, c))
                total = 0
                for inside in product((0, 1), repeat=2*r-1):
                    path = (0,) + inside + (0,)
                    value = q**sum(inside)
                    for x, y in zip(path, path[1:]):
                        value *= matrix[x][y]
                    total += value
                assert total == v and v >= a**(2*r)
                cases += 1
    # For uniform y in [0,1] and H_k(y)=y^k, the phase y=1 has no
    # probability atom. The exact 2r moment is 1/(2rk+1).
    for k in range(1, 21):
        r = 256
        assert F(49, 50)**(2*r) < F(1, 2*r*k+1) < 1
        assert F(1, k+1) <= F(1, 2)
    print(f"{cases} heat-buffer products and 20 continuous phase moment controls.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    differencing()
    boost()
    shells()
    weights()
    phases()
