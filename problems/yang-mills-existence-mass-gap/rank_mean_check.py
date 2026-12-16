"""Predictable line increments and scalar mean preservation.

The finite matrix checks use rational arithmetic. The Gaussian integrals
are one-dimensional numerical controls with a visible first-order
countertest when the covariance-orthogonality condition is removed.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, fsum, pi, sqrt


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def times(c, v):
    return tuple(c*x for x in v)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def shift(S, eps, u):
    return tuple(tuple(S[i][j]-eps*u[i]*u[j] for j in range(2)) for i in range(2))


def apply(S, x):
    return tuple(dot(row, x) for row in S)


def split(x, u, t):
    e = Q(1, 9)
    S = ((2, Q(1, 3)), (Q(1, 3), 1))
    w = (Q(1, 2), Q(5, 2))
    y = (Q(2, 7), Q(-1, 4))
    S1 = shift(S, e, u)
    assert add(y, apply(S, x)) == add(add(y, times(e*dot(x, u), u)), apply(S1, x))
    assert dot(w, apply(S, w)) == dot(w, apply(S1, w))+e*dot(w, u)**2
    posterior = add(y, times(e*dot(x, u)+t, u))
    loss = dot(w, add(posterior, times(-1, add(y, times(e*dot(x, u), u)))))
    assert loss == t*dot(w, u)


def increments(q, eta):
    states = [(a, b) for a, b in product((-1, 1), repeat=2)]
    probabilities = [q, 1/7, 1/5, 1-q-1/7-1/5]
    mean = sum(w*a*b for (a, b), w in zip(states, probabilities))
    f = [a*b-mean for a, b in states]
    grad = [sum(w*h*x[j] for x, w, h in zip(states, probabilities, f)) for j in range(2)]
    h = sqrt(dot(grad, grad))
    good, bad = times(1/h, (-grad[1], grad[0])), times(1/h, grad)
    assert abs(dot(good, grad)) < 1e-12

    def case(u):
        v = [dot(x, u) for x in states]

        def second(z):
            w = [p*exp(z*sqrt(eta)*a-eta*a*a/2) for p, a in zip(probabilities, v)]
            a = fsum(p*b for p, b in zip(w, f))
            return exp(-z*z/2)*a*a/fsum(w)
        return fsum(second(i/25) for i in range(-250, 251))/(25*sqrt(2*pi))
    return case(good), case(bad)


if __name__ == "__main__":
    checked = 0
    for args in product(product((-1, 2, 4), repeat=2),
                        [(Q(3, 5), Q(4, 5)), (0, 1), (1, 0)], (-2, 1, 3)):
        split(*args)
        checked += 1
    trials = 0
    for q, step in product((.1, .2, .4, .6), (1e-3, 1e-4, 1e-5)):
        a, b = increments(q, step)
        c, d = increments(q, step/2)
        assert a <= 4*step**2 and b > .001*step
        assert 3.94 < a/c < 4.06 and 1.96 < b/d < 2.04
        trials += 1
    print(checked, "exact increment splits,", trials, "orthogonal and aligned variance controls")
