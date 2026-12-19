"""Finite checks of weighted-cells.tex with Python's standard library only.

At the matrix test the exponent base is two, so the entire ground-state
example, including the Schur complements for positivity, is rational.
The later scalar and translation checks are numerical.
"""
from fractions import Fraction as F
import cmath
from math import exp, pi, sin


def matrix(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(a, b):
    cols = list(zip(*b))
    return matrix(len(a), lambda i, j: dot(a[i], cols[j]))


def sub(a, b):
    return matrix(len(a), lambda i, j: a[i][j]-b[i][j])


def plus(a, b):
    return matrix(len(a), lambda i, j: a[i][j]+b[i][j])


def comm(a, b):
    return sub(mul(a, b), mul(b, a))


def scale(a, x):
    return matrix(len(a), lambda i, j: x*a[i][j])


def diagonal(v):
    return matrix(len(v), lambda i, j: v[i] if i == j else F(0))


def positive_definite(a):
    b = [row[:] for row in a]
    n = len(b)
    assert b == list(map(list, zip(*b)))
    for i in range(n):
        assert b[i][i] > 0
        for j in range(i+1, n):
            r = b[j][i]/b[i][i]
            for k in range(i+1, n):
                b[j][k] -= r*b[i][k]


def ground(n):
    u = [F(2)**i for i in range(n)]
    B = diagonal([1/d for d in u])
    Binv = diagonal(u)
    X = mul(B, B)
    tau = F(1, 128)

    def entry(i, j):
        if i == j:
            return F(0)
        q = i-j
        return -tau/(q*(F(2)**q-F(2)**(-q)))

    H = matrix(n, entry)
    for i in range(n):
        H[i][i] = -dot(H[i], u)/u[i]
    assert all(dot(row, u) == 0 for row in H)
    # Nullspace contains u. The principal minor proves exact nullity one.
    positive_definite([row[1:] for row in H[1:]])
    first = comm(H, X)
    second = comm(H, first)
    T = mul(mul(Binv, H), B)
    TT = list(map(list, zip(*T)))
    J = sub(T, TT)
    S = scale(plus(T, TT), F(1, 2))
    assert J == matrix(n, lambda i, j: -tau/(i-j) if i != j else F(0))
    assert J == mul(mul(Binv, first), Binv)
    assert plus(comm(S, J), mul(J, J)) == mul(mul(Binv, second), Binv)

    Y = plus(X, second)
    positive_definite(sub(Y, scale(X, F(1, 2))))
    positive_definite(sub(scale(X, F(3, 2)), Y))
    # Reproduce the spectral multiplier block by block.
    V = mul(comm(H, B), Binv)
    expected = matrix(n, lambda i, j: u[j]/(u[i]+u[j])*J[i][j])
    assert V == expected
    assert plus(mul(B, V), mul(V, B)) == mul(B, J)
    energy = sum(map(sum, H))/n
    harmonic = sum((n-k)*F(2**k-1, 2**k+1)/k for k in range(1, n))
    assert energy == tau*harmonic/n
    assert sum(map(sum, V))/n == energy
    return energy


def filters():
    # Derivative and coherent-average multipliers on a varying finite
    # set of detunings. Compare direct quadrature with the analytic
    # Laplace multiplier used in the compact-average example.
    for shift in (-3., -1., -.125, 0., .375, 2., 4.):
        count = 20000
        dv = 30/count
        integral = sum(cmath.exp((-1+1j*shift)*(j+.5)*dv).real
                       for j in range(count))*dv
        assert abs(integral-1/(1+shift**2)) < 3e-7
    # Small relative translation within an exponential window.
    for n in range(1, 65):
        for k in range(-100, 101):
            u = k/16
            v = sin(n*pi/19)
            x = exp(-abs(u))
            y = exp(-abs(u-v))
            assert abs(y-x) <= (exp(abs(v))-1)*x + 1e-14
    # A signed amplitude can disappear on averaging. Some control of
    # the detuning in the prepared norm is indispensable.
    grid = [1j**i for i in range(4)]
    assert abs(sum(grid)) == 0
    assert sum(abs(t)**2 for t in grid) == 4
    for j in range(1, 20):
        for k in range(1, 15):
            a, z = F(j, 17), F(k, 19)
            b = max(F(0), (7*a-z)/8)
            c = (9*a+z)/8
            assert c <= 2*b+z
            assert b**2 >= (z*z+c*c)/8-2*z*z


if __name__ == "__main__":
    energies = [ground(n) for n in (2, 3, 4, 6, 8, 12, 16)]
    assert all(x < y for x, y in zip(energies, energies[1:]))
    filters()
    print("7 exact rational ground-state and relative-derivative systems")
    print("7 numerical Laplace transforms, 12864 shifts and 266 scalar bounds")
    print("One cancellation countertest. No asymptotic or field theory claim follows.")
