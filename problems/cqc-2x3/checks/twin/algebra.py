"""Separate rational checks of the algebra between the score minimum and the matrix.
No array or computer algebra library is required. These checks complement the
identities in the paper. Only the interval program proves the finite cover.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def check(name, value):
    if not value:
        raise ArithmeticError(name)


def solve(a, b):
    n = len(b)
    rows = [list(row) + [v] for row, v in zip(a, b, strict=True)]
    for i in range(n):
        check("positive pivot", rows[i][i] > 0)
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [v - rows[j][i] * w
                           for v, w in zip(rows[j], rows[i], strict=True)]
    return [row[-1] for row in rows]


def direct(U, X, N, nu, a, b, H, r, u, d):
    # r and b are squares for these tests. Use actual unscaled scores.
    alpha = F(isqrt(r.numerator), isqrt(r.denominator))
    beta = alpha * F(isqrt(b.numerator), isqrt(b.denominator))
    check("squares", alpha**2 == r and beta**2 == r*b)
    S = r*U
    j = 1/a
    L, M = beta*X, alpha*N
    gram = [[1-j*S/3, j*L, j*M],
            [j*L, 1-j*L*L/(3*S), -j*L*M/(3*S)],
            [j*M, -j*L*M/(3*S), 1-j*M*M/(3*S)]]
    target = [d, beta*d, alpha*(u-nu*d)]
    q = solve(gram, target)
    value = d*d - sum(m*n for m, n in zip(target, q, strict=True))
    return value/r + u*u*H - (u*u+d*d)/2**16


def endpoint(U, X, N, nu, a, b, H, r):
    S = r*U
    h = b*X*X+N*N
    j = 1/(a-S/3)
    v = F(1, 3)+S*j
    D = U*a-v*h
    P = v/D
    Y = b*X-nu*N-h*j
    T = nu+N*j
    A = H-1-F(1, 2**16)-N*N*P
    B = T-P*N*Y
    C = -U*j/3-b*(1-j*X)**2-T*T-P*Y*Y-F(1, 2**16)
    return (A, B, C), (j, v, D, P, Y, T)


def test_endpoints():
    cases = 0
    for i, X, N, nu in product(range(1, 5), [0, 1, 4], [-3, 0, 1], [0, 2]):
        U, X, N, nu = F(3+i, 4), F(X, 7), F(N, 9), F(nu, 19)
        b, r, H = F(i, 5)**2, F(i, 12)**2, F(11, 10)
        results = []
        for a in [F(1), F(21, 25)]:
            args = U, X, N, nu, a, b, H, r
            val, aux = endpoint(*args)
            results.append((val, aux))
            A, B, C = val
            for u, d in [(0, 1), (1, 0), (2, -3), (0, 0)]:
                u, d = F(u), F(d)
                check("score minimum", direct(*args, u, d) == A*u*u+2*B*u*d+C*d*d)
                cases += 1
        ((v0, aux0), (v1, aux1)) = results
        j0, m0, D0, P0, Y0, T0 = aux0
        j1, m1, D1, P1, Y1, T1 = aux1
        dj = j0*j1
        dp = U*(m0+r*U*dj)/(D0*D1)
        h = b*X*X+N*N
        dots = (-N*N*dp, N*(dj*(1+P1*h)-dp*Y0),
                dj*(b*X*(2-(j0+j1)*X)-U/3-N*(T0+T1)+P1*h*(Y0+Y1))-dp*Y0**2)
        check("divided slopes", all(x+F(4, 25)*z == y for x, y, z in zip(v0, v1, dots, strict=True)))
    print("score minima checked by elimination", cases)


def polynomial():
    # Recurrence for the tangent values versus a difference of monomials.
    count = 0
    for a, b in product([F(1, 4), F(7, 8), F(1)], [F(-1), F(0), F(1, 4), F(1)]):
        v = vz = vy = F(0)
        for i in range(1, 192):
            vy = b*vy+v
            vz = b*vz+(i*(i-1)*a**(i-2) if i > 1 else 0)
            v = b*v+i*a**(i-1)
            if i % 2 == 0:
                continue
            n = i+1
            if a == b:
                check("repeated nodes", v == n*(n-1)*a**(n-2)/2)
                z = n*(n-1)*(n-2)*a**(n-3)/6
                check("repeated-node slopes", vy == z and vz == 2*z)
            else:
                check("divided difference", (b-a)**2*v == b**n-a**n-n*a**(n-1)*(b-a))
                check("first slope", (b-a)**2*vz-2*(b-a)*v == -n*(n-1)*a**(n-2)*(b-a))
                check("second slope", (b-a)**2*vy+2*(b-a)*v == n*(b**(n-1)-a**(n-1)))
            count += 1
    print("divided differences and slopes", count)


if __name__ == "__main__":
    test_endpoints()
    polynomial()
