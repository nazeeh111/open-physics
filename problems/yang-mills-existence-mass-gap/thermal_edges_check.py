#!/usr/bin/env python3
"""Rational controls for Small thermal energy differences and the vacuum threshold.

These are algebra tests and countermodels. They do not implement the
interacting continuum construction or a physical charge limit.
"""
from fractions import Fraction as Q
from math import lcm
from random import Random


def product(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def chain(x, *ops):
    for op in ops:
        x = product(x, op)
    return x


def adj(a):
    return [list(row) for row in zip(*a)]


def power(a, n):
    v = [[int(i == j) for i in range(len(a))] for j in range(len(a))]
    for _ in range(n):
        v = product(v, a)
    return v


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def schatten_power(a, q):
    assert q > 0 and q % 2 == 0
    return trace(power(product(adj(a), a), q//2))


def geometric_bound(x, terms):
    """Exact x <= product(v**r) for nonnegative rational inputs."""
    assert x >= 0 and all(v >= 0 and r >= 0 for v, r in terms)
    period = lcm(*(r.denominator for _, r in terms))
    rhs = 1
    for v, r in terms:
        rhs *= v**int(period*r)
    assert x**period <= rhs
    return x**period == rhs


def heat(e, n):
    # Energies in units of log(2).
    return [[Q(2)**(-n*x) if i == j else 0 for i, x in enumerate(e)]
            for j in range(len(e))]


def filtered(a, e):
    return [[x*{1: Q(1, 5), 2: Q(1, 3), 3: Q(1, 7)}.get(e[i]-e[j], 0)
             for j, x in enumerate(r)] for i, r in enumerate(a)]


def spectral(a, e, n, b):
    return sum(x*x*Q(2)**(-2*b*e[i]-2*(n-b)*e[j])
               for i, r in enumerate(a) for j, x in enumerate(r))


def transfers():
    rng = Random(349)
    total = strict = mismatch = 0
    for energies in [(0, 1, 2), (0, 0, 1, 3), (1, 2, 3, 4)]:
        def random_kernel():
            return [[Q(rng.randint(-4, 4), 5) for _ in energies] for _ in energies]

        def H(s):
            return heat(energies, s)

        for period in (24, 32):
            r, width, d, L, u = 1, 2, 2, 2, 2
            wall = period//2 - width
            v = period//2 - width - u - d - L
            theta = Q(u, wall)
            assert 0 < theta < 1 and v > 0 and 2*r == width
            q0 = period//width
            q = period//(width+u)
            assert Q(1, q) == (1-theta)/q0 + theta/2
            assert Q(1, q)+Q(d+v+L, period) == Q(1, 2)
            Z = trace(H(period))
            for _ in range(5):
                D = chain(H(r), random_kernel(), H(r))
                W = chain(H(r), random_kernel(), H(r))
                F = filtered(D, energies)
                A = chain(H(u), adj(F))
                U = schatten_power(chain(F, H(wall)), 2)
                for b in (1, 2, 3):
                    measured = chain(H(b), F, H(wall-b))
                    assert schatten_power(measured, 2) == spectral(F, energies, wall, b)
                    assert U == spectral(F, energies, wall, 0)
                    assert U <= (2**(6*b))*schatten_power(measured, 2)
                    if U > schatten_power(measured, 2):
                        mismatch += 1
                eq = geometric_bound(schatten_power(A, q), [
                    (schatten_power(F, q0), (1-theta)*q/q0),
                    (U, theta*q/2)])
                strict += int(not eq)
                Y = chain(A, H(d), W, H(v))
                full = chain(H(2*v), adj(W), H(d), F,
                             H(2*u), adj(F), H(d), W)
                assert schatten_power(Y, 2) == trace(full)
                # Each width divided by P gives its reciprocal Schatten exponent.
                # The unnormalized trace at total length P is Z.
                geometric_bound(trace(full)/Z, [
                    (schatten_power(F, q0)/Z, 2*(1-theta)/q0),
                    (U/Z, theta),
                    (schatten_power(W, period//L)/Z, Q(2*L, period))])
                total += 1
    assert strict and mismatch
    print("Two-sided heat and norm tests", total, "strict interpolation", strict,
          "missing shift factor detected", mismatch)


def countermodels():
    m, d, M, t = 3, 1, 6, 2
    e = (0, m, m+d, M)
    Y = [[int({i, j} in ({0, 3}, {1, 2})) for j in range(4)] for i in range(4)]
    reduced = [[int({i, j} == {0, 3}) for j in range(4)] for i in range(4)]
    assert Y[0] == reduced[0]
    X = [[int(i != j) for j in range(2)] for i in range(2)]
    levels = [x+i*d for x in e for i in (0, 1)]
    for p in (12, 20, 32, 48, 96):
        Z = trace(heat(e, p))
        Z2 = 1+Q(2)**(-p*d)
        # A rational multiplier supported on one energy step in this spectrum.
        def num(ee, j):
            one = [[Q(w, 5)*int(ee[i]-ee[k] == 1) for k, w in enumerate(r)]
                   for i, r in enumerate(j)]
            return spectral(one, ee, p//2, t)
        assert num(e, Y) == Q(2)**(-p*m-2*t*d)/25
        assert num(e, reduced) == 0
        assert spectral(Y, e, p//2, t) == sum(Q(2)**(-a) for a in
            (2*t*M, (p-2*t)*M, p*m+2*t*d, p*m+(p-2*t)*d))
        perturbed = [[Y[i//2][j//2]*(i%2 == j%2)
                      + Q(int(i//2 == j//2), p)*X[i%2][j%2]
                      for j in range(8)] for i in range(8)]
        extra = num(levels, perturbed)/(Z*Z2) - num(e, Y)/Z
        assert extra == Q(2)**(-2*t*d)/(25*p*p*Z2)
        assert extra > num(e, Y)/Z
    print("Gapped cyclic limit with a polynomial finite-period error, 5 periods")


def boosts():
    tested = 0
    for k in range(1, 50):
        scale = Q(1, 2**k)
        speeds = (scale/2, scale/3, scale/5)
        for v in speeds:
            assert (2+v/3) != (2+v/5)
        # Recover J(0) after clearing the denominator of the 01 block.
        for J, S in ((Q(1, 4), -7), (0, 3), (-1, 2)):
            def numerator(v):
                return (1+v*v)*J+v*S
            n = Q(0)
            for x in speeds:
                factor = Q(1)
                for y in speeds:
                    if y != x:
                        factor *= -y/(x-y)
                n += factor*numerator(x)
            assert n == J
            tested += 1
    print("Analytic recovery from three nonzero boosts", tested)


if __name__ == "__main__":
    transfers()
    countermodels()
    boosts()
