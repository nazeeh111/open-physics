"""Rational matrix checks for the selected Gaussian chain."""
from fractions import Fraction as Q
from itertools import product
from math import prod, exp, log


def mul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def inverse_matrix_test(r, k):
    n = k+1
    g = [[prod(r[min(i,j):max(i,j)]) for j in range(n)] for i in range(n)]
    p = [[Q(0) for _ in range(n)] for _ in range(n)]
    p[0][0] = p[-1][-1] = Q(1, 2)
    u = [(1-x)/(1+x) for x in r]
    for i, y in enumerate(u):
        p[i][i] += (1/y+y)/4
        p[i+1][i+1] += (1/y+y)/4
        p[i][i+1] = p[i+1][i] = (y-1/y)/4
    q = mul(p, g)
    assert all(q[i][j] == (i == j) for i, j in product(range(n), repeat=2))
    weights = [Q(1, 2)]+[Q(1)]*(n-2)+[Q(1, 2)]
    signs = [w*(-1)**i for i, w in enumerate(weights)]

    def quadratic(c):
        return sum(c[i]*g[i][j]*c[j] for i, j in product(range(n), repeat=2))

    L = sum(u)
    low = quadratic(weights)
    high = quadratic(signs)
    assert low*(1+L) >= k*k and high <= L
    if len(set(r)) == 1:
        t = r[0]
        b = t/(1-t*t)
        z = (1-t)/(1+t)
        diag = [(1-t)]+[z]*(k-1)+[1-t]
        for i in range(k):
            p[i][i] += b
            p[i+1][i+1] += b
            p[i][i+1] += b
            p[i+1][i] += b
        assert all(p[i][j] == (i == j)/diag[i] for i, j in product(range(n), repeat=2))
        eta = sum(v*w*w for v, w in zip(diag, weights))/low
        assert z*z <= eta <= z*z+z/k
        assert 1/(1+b*4/z) == z*z
        return len([v for v in diag[1:-1] if v != z*z])
    return 0


if __name__ == "__main__":
    cases = negative = 0
    for k in range(1, 13):
        for r in ((Q(1, 3),), (Q(3, 4),), (Q(19, 20),), (Q(1, 5), Q(4, 5)), (Q(1, 2), Q(1, 4), Q(2, 3))):
            negative += inverse_matrix_test([r[i % len(r)] for i in range(k)], k)
            cases += 1
    obstruction = 0
    for beta in range(5, 90):
        # Binary sign estimator eta <= 4 exp(-beta/2).
        d = 4*exp(-beta/2)
        if d-1-log(d) > 2*log(2):
            obstruction += 1
    assert obstruction > 75
    print(cases, "precision identities,", negative, "wrong squared interior variances,",
          obstruction, "scalar averaged-covariance obstructions")
