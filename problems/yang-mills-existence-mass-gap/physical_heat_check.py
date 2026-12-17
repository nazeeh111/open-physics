#!/usr/bin/env python3
"""Independent finite checks for Wilson transfer energies and diffusion on time slabs.

No external libraries. All assertions except gaussian_profile use exact rational
arithmetic. The finite-state tests check the path and deletion algebra, while
Gaussian chaos tests exercise the generator and prediction comparison.
"""
from fractions import Fraction as R
from itertools import product
from math import cos, cosh, erfc, exp, pi, sinh, sqrt


def transpose(a):
    return list(map(list, zip(*a)))


def matmul(a, b):
    columns = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in columns]
            for row in a]


def scalar(c, a):
    return [[c*x for x in row] for row in a]


def plus(a, b):
    return [[x+y for x, y in zip(row, col)] for row, col in zip(a, b)]


def eye(n):
    return [[R(i == j) for j in range(n)] for i in range(n)]


def mpow(a, n):
    y = eye(len(a))
    for _ in range(n):
        y = matmul(y, a)
    return y


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def inverse(a):
    n = len(a)
    work = [v+w for v, w in zip(a, eye(n))]
    for j in range(n):
        pivot = work[j][j]
        assert pivot != 0
        work[j] = [x/pivot for x in work[j]]
        for i in range(n):
            if i != j:
                c = work[i][j]
                work[i] = [x-c*y for x, y in zip(work[i], work[j])]
    result = [w[n:] for w in work]
    assert matmul(a, result) == eye(n)
    return result


def strictly_positive(a):
    assert a == transpose(a)
    while a:
        assert a[0][0] > 0
        a = [[a[i][j]-a[i][0]*a[0][j]/a[0][0]
              for j in range(1, len(a))]
             for i in range(1, len(a))]


def gaussian_chaos(n, z):
    size = n+2
    beta = z/(1-z*z)
    cov = [[z**abs(i-j) for j in range(size)] for i in range(size)]
    precision = inverse(cov)
    assert all(precision[i][i+1] == -beta for i in range(size-1))
    assert all(precision[i][j] == 0
               for i in range(size) for j in range(size) if abs(i-j) > 1)
    for degree in (1, 2):
        tuples = list(product(range(size), repeat=degree))
        # Wick basis, divided by sqrt(degree!). On symmetric tensors the
        # inner product is the tensor covariance and D is the Kronecker sum.
        gram = []
        generator = []
        for a in tuples:
            grow, drow = [], []
            for b in tuples:
                c = R(1)
                d = R(0)
                for i in range(degree):
                    c *= cov[a[i]][b[i]]
                    if all(a[j] == b[j] for j in range(degree) if j != i):
                        d += precision[a[i]][b[i]]
                grow.append(c)
                drow.append(d)
            gram.append(grow)
            generator.append(drow)
        identity = eye(len(tuples))
        bd = plus(identity, scalar(-2*beta,
                  inverse(plus(generator, scalar(2*beta, identity)))))
        source = [tuples.index((i,)*degree) for i in range(1, size-1)]
        measurement = matmul(gram, bd)
        compressed = [[measurement[i][j] for j in source] for i in source]
        eigen = z**degree
        q = (1-eigen**2)/(1+eigen**2)
        strictly_positive(plus(scalar(q, eye(n)), scalar(-1, compressed)))
        # Exact residual variance from the three-slice Gram.
        coeff = [-eigen/(1+eigen**2), R(1), -eigen/(1+eigen**2)]
        assert sum(coeff[i]*coeff[j]*eigen**abs(i-j)
                   for i in range(3) for j in range(3)) == q


def zero_two():
    return [[R(0), R(0)], [R(0), R(0)]]


def periodic_mark(n, rho, k, gap):
    # Positive symmetric two-state transfer. Insert a time-asymmetric word.
    t = [[R(3, 4), R(1, 4)], [R(1, 4), R(3, 4)]]
    w = 2*n+5
    gap += 3*w
    z = trace(mpow(t, k*(w+gap)))
    free = mpow(t, w)
    idle = mpow(t, gap)
    word = [[R(1), R(-1, 2)], [R(2, 3), R(-1, 3)]]
    observation = [[t[i][j]*word[i][j] for j in range(2)] for i in range(2)]
    q = []
    for j in range(n+2):
        side = mpow(t, n+2-j)
        numerator = matmul(matmul(side, observation), side)
        denom = mpow(t, w-2*j)
        q.append([[a/b for a, b in zip(row, norm)]
                  for row, norm in zip(numerator, denom)])
    cell = zero_two()
    costs = zero_two()
    endpoint = zero_two()
    c = [zero_two() for _ in range(n+2)]
    b = [R(0)] + [(1-rho)*rho**(j-1) for j in range(1, n+1)]
    for states in product(range(2), repeat=w+1):
        left, right = states[0], states[-1]
        p = R(1)
        for x, y in zip(states, states[1:]):
            p *= t[x][y]
        y = [q[j][states[j]][states[w-j]] for j in range(n+2)]
        a = sum(b[j]*y[j] for j in range(1, n+1))
        assert a+rho**n*y[n] == y[0]+sum(
            rho**(j-1)*(y[j]-y[j-1]) for j in range(1, n+1))
        cost = sum(b[j]**2*(y[j]-(y[j-1]+y[j+1])/2)**2
                   for j in range(1, n+1))
        cell[left][right] += p*a*a
        costs[left][right] += p*cost
        endpoint[left][right] += p*(a+rho**n*y[n])**2
        for j in range(n+2):
            c[j][left][right] += p*y[j]**2

    def repeat(first, remaining):
        out = matmul(first, idle)
        for j in range(1, k):
            mark = transpose(remaining) if j % 2 else remaining
            out = matmul(matmul(out, mark), idle)
        return trace(out)/z

    assert repeat(free, free) == 1
    base = repeat(cell, free)
    total = repeat(cell, cell)
    deleted = repeat(free, cell)
    assert base >= (1-rho**n)**2*repeat(c[0], free)
    assert total >= base**k > 0
    assert deleted**k <= total**(k-1)
    weighted = [repeat(u, cell) for u in c]
    delta = [R(0)]+[w1-w0 for w0, w1 in zip(weighted, weighted[1:])]
    assert min(delta) >= 0
    assert repeat(costs, cell) == sum(
        b[j]**2*(delta[j]+delta[j+1])/4 for j in range(1, n+1))
    assert repeat(endpoint, cell) == weighted[0]+sum(
        rho**(2*(j-1))*delta[j] for j in range(1, n+1))
    # A rational upper bound on the square-root expression, using
    # 2 a b <= a^2+b^2, checks the endpoint accounting.
    assert 4*repeat(costs, cell) <= (1-rho)**2*(
        2*(1+1/rho**2)*(total+rho**(2*n)*deleted)
        +rho**(2*n-2)*deleted)


def weighted_residual():
    # One active time with arbitrary left and right weights.
    p = [[R(3, 5), R(2, 5)], [R(2, 5), R(3, 5)]]
    f = [R(3, 8), R(-4, 7)]
    u = [R(2, 9), R(1, 7)]
    v = [R(9, 10), R(4, 5)]
    w = [x*y for x, y in zip(u, v)]

    def step(x):
        return [sum(a*b for a, b in zip(row, x)) for row in p]

    exact = sum(w[j]*p[i][j]*p[j][l]*(f[j]-(f[i]+f[l])/2)**2
                for i, j, l in product(range(2), repeat=3))/2
    f1, w1 = step(f), step(w)
    assert exact == sum(w[j]*f[j]*(f[j]-f1[j])
                        + w[j]*(f[j]-f1[j])**2/2
                        + (w1[j]-w[j])*f[j]**2/2 for j in range(2))/2


def gaussian_profile():
    # Numerical diagnostic only. The other checks are rational.
    e, s = 0.7, 0.8
    target = [erfc(e*sqrt(s)), 1-e*sqrt(s)/sqrt(1+s*e*e)]
    n = 8192
    for power in (4, 6, 8):
        h = 2.0**(-power)
        c = 2*s/h**2
        a, b = sinh(h*e), cosh(h*e)
        coeff = [cos(2*pi*j/n) for j in range(n)]
        weight = [a/(b-u)/n for u in coeff]
        heat = sum(w*exp(-c*(b-u)) for u, w in zip(coeff, weight))
        tangent = sum(w*exp(-c*(b/u-1))
                      for u, w in zip(coeff, weight) if u > 0)
        resolvent = sum(w/(1+c*(b-u)) for u, w in zip(coeff, weight))
        lower = 1-a/sqrt(a*a+(2*c-1)/c**2)
        assert tangent <= heat and lower <= resolvent
        assert abs(heat-target[0])+abs(resolvent-target[1]) < h*h
        print(f"numerical h = 1/{2**power}, heat {heat:.9f}, "
              f"resolvent {resolvent:.9f}")
    print(f"numerical limiting values {target[0]:.9f} and {target[1]:.9f}")


if __name__ == "__main__":
    for z, n in [(R(1, 3), 1), (R(7, 8), 2), (R(4, 5), 3),
                 (R(13, 14), 4)]:
        gaussian_chaos(n, z)
    for case in [(1, R(1, 3), 2, 1), (2, R(3, 5), 4, 3),
                 (3, R(5, 6), 6, 2)]:
        periodic_mark(*case)
    weighted_residual()
    print("exact Gaussian chaos, periodic alternating-cell and weighted residual checks passed")
    gaussian_profile()
