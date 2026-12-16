"""Checks for the thermal tilt review using rational blocks and binary entropy."""
from fractions import Fraction as Q
from itertools import product
from math import cos, sin, sqrt, log, exp, log1p
from random import Random


def matrix(f):
    return [[Q(f(i, j)) for j in range(4)] for i in range(4)]


def multiply(a, b):
    return matrix(lambda i, j: sum(a[i][k] * b[k][j] for k in range(4)))


def transpose(a):
    return matrix(lambda i, j: a[j][i])


def add(a, b, c=1):
    return matrix(lambda i, j: a[i][j] + c*b[i][j])


def inverse(a):
    identity = matrix(lambda i, j: i == j)
    rows = [x+y for x, y in zip(a, identity)]
    # Each pivot is strictly positive for a positive-definite matrix.
    for j in range(4):
        assert rows[j][j] > 0
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(4):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    result = [row[4:] for row in rows]
    assert multiply(a, result) == identity
    return result


def qnorm2(a):
    # Projection onto the middle two coordinates of the vacuum column.
    return a[1][0]**2 + a[2][0]**2


def regularized_columns():
    rng = Random(378045)
    cases = noncommuting = 0
    for p, power, direction in product([1, 3, 9, 30], [0, 3, 12, 48], [-1, 1]):
        for _ in range(4):
            k = 32*p*p
            y = matrix(lambda i, j: rng.randint(-2, 2)*Q(p, 8))
            for i in range(4):
                for j in range(i):
                    y[j][i] = y[i][j]
            y[1][0] = y[0][1] = Q(3, 8)+Q(rng.randint(0, 4), 8)
            y[3][3] = direction*10**power
            # P_s projects onto the first three coordinates. A bound on
            # that block survives arbitrarily large high-energy entries.
            assert sum(x*x for row in y for x in row[:3]) <= 4*p*p
            b = matrix(lambda i, j: y[i][j]/k)
            identity = matrix(lambda i, j: i == j)
            mean, t = matrix(lambda i, j: 0), identity
            for z, w, high in [(Q(0), Q(1, 5), 1),
                               (Q(1, 64), Q(3, 5), -1),
                               (Q(-1, 64), Q(1, 5), -1)]:
                u = matrix(lambda i, j: i == j)
                u[3][3] = high
                u[1][1] = u[2][2] = (1-z*z)/(1+z*z)
                u[1][2], u[2][1] = -2*z/(1+z*z), 2*z/(1+z*z)
                assert multiply(transpose(u), u) == identity
                assert 2-2*u[1][1] <= Q(1, 16)**2
                c = multiply(u, multiply(b, transpose(u)))
                mean = add(mean, c, w)
                t = add(t, multiply(c, c), w)
            r = inverse(t)
            d = multiply(mean, r)
            lost = add(identity, r, -1)
            assert sum(row[0]**2 for row in lost) <= Q(2*p, k)**2
            assert qnorm2(add(d, mean, -1)) <= Q(2*p, k)**4
            assert qnorm2(mean) >= (Q(15, 16)*Q(3, 8*k))**2
            assert qnorm2(d) >= Q(1, 5*k)**2
            plus = add(d, transpose(d))
            minus = add(d, transpose(d), -1)
            assert max(qnorm2(plus), qnorm2(minus))/4 >= Q(1, 10*k)**2
            assert transpose(d) == multiply(r, transpose(mean))
            noncommuting += int(transpose(d) != d)
            cases += 1
    assert noncommuting > 90
    return cases, noncommuting


def signs_and_costs():
    cases = reversed_sign = 0
    for j, c in product(range(1, 100), [1, 2, 4, 8]):
        x = j/100
        a = 2*x
        u = sqrt(a/(4*c))
        g = x*sin(2*u)
        assert 4*a*u/3 <= 2*g <= 8*a*u/3
        gain = ((1+g/c)*log1p(g/c)+(1-g/c)*log1p(-g/c))/2
        assert gain >= a**3/(18*c**3)
        cost = x*sin(u)**2
        assert cost <= a*a/(6*c)
        assert gain-a*cost/(6*c*c) >= a**3/(36*c**3)
        reversed_sign += int(-2*g < 4*a*u/3)
        cases += 1
    return cases, reversed_sign


def envelopes():
    # U -> log V(exp(-U)) is piecewise linear on [0,128], then of
    # slope -5. The initial and terminal constants are both zero.
    rng = Random(183)
    cases = long_drop = 0
    for _ in range(60):
        slope = [3]*128
        for _ in range(64):
            slope[rng.randrange(128)] += rng.randrange(6)
        assert sum(slope) <= 6*128
        for n in (7, 8, 12, 30):
            # e = A_n - B, b = -B
            e, b, lost = 0, 0, Q(0)
            for d in slope:
                if d >= n:
                    lost += int(e > 0 or d > n)
                else:
                    lost += min(1, Q(e, n-d))
                e = max(0, e+d-n)
                b += d
            assert (n-3)*lost <= b-3*128-e <= 3*128
            long_drop += int(lost > 0)
            cases += 1
    assert long_drop > 40
    return cases, long_drop


def slab_counterexamples():
    cases = 0
    for n in range(4, 161, 4):
        occ = [int(i < n//2) for i in range(n)]
        assert sum(occ) == n//2
        assert sum(occ[i]*occ[(i+n//2)%n] for i in range(n)) == 0
        for x in (0.2, 0.6, 1., 2., 4.):
            p = 1/(1+exp(x))
            benefit = -p*log(p)-(1-p)*log1p(-p)-p*x
            assert benefit > log1p(exp(-x))/2
            assert abs(benefit-log1p(exp(-x))) < 1e-14
            cases += 1
    return cases


if __name__ == "__main__":
    print("Column tests and noncommuting adjoints", regularized_columns())
    print("Binary tests and sign failures", signs_and_costs())
    print("Envelopes and positive losses", envelopes())
    print("Slab counterexamples", slab_counterexamples())
