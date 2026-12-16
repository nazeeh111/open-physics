#!/usr/bin/env python3
"""Rational identities for The spin-two threshold of a stress tensor.

Use Python 3.10 or later. No extrapolation in volume or distance is used.
The 4D Euclidean scalar covariance in the Wick checks is 1/|z|^2.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


D = range(4)


def delta(i, j):
    return int(i == j)


def skew(a, b, i, j):
    return delta(i, a)*delta(j, b) - delta(i, b)*delta(j, a)


def coefficient(a, b, i, j, k, y):
    """Coefficient of partial_k chi in 2 K^{ab}_{ij}."""
    return (delta(k, y)*skew(a, b, i, j) + delta(i, y)*skew(a, b, j, k)
            + delta(j, y)*skew(a, b, k, i))


def flux_checks():
    first, second, trace = 0, 0, 0
    for a, b, j, k in product(D, repeat=4):
        assert sum(coefficient(a, b, i, j, k, i) for i in D) == -2*skew(a, b, k, j)
        first += 1
    for a, b, j, y in product(D, repeat=4):
        for i, k in combinations_with_replacement(D, 2):
            assert coefficient(a, b, i, j, k, y) + coefficient(a, b, k, j, i, y) == 0
            second += 1
    for i, b in product(D, repeat=2):
        for p, q in combinations_with_replacement(D, 2):
            t = [[int((a, j) in {(p, q), (q, p)}) for j in D] for a in D]
            theta = sum(t[a][a] for a in D)
            val = sum(skew(a, b, i, j)*(3*t[j][a] - delta(j, a)*theta)
                      for a, j in product(D, repeat=2))
            assert val == 3*t[i][b]
            trace += 1
    print(f"Flux coefficients: {first} gradients, {second} Hessian terms, {trace} traces")


def tensor_checks():
    """Boost five traceless spatial matrices and one independent scalar."""
    coefs = []
    for i, j in combinations(range(3), 2):
        coefs.append((2, [[int((a, b) in {(i, j), (j, i)}) for b in range(3)]
                          for a in range(3)]))
    for v in ((1, -1, 0), (1, 1, -2)):
        coefs.append((sum(i*i for i in v), [[x*delta(a, b) for b in range(3)]
                                           for a, x in enumerate(v)]))
    samples = 0
    for z, mass in product((Q(0), Q(1, 17), Q(2, 5), Q(3, 4), Q(99, 100)),
                           (Q(1, 3), Q(1), Q(5, 2))):
        c, u = (1 + z*z)/(1 - z*z), 2*z/(1 - z*z)
        p = (mass*c, 0, 0, mass*u)
        vectors = ((0, 1, 0, 0), (0, 0, 1, 0), (u, 0, 0, c))
        h = c*c + u*u
        total = Q()
        for norm, table in coefs:
            t = [[sum(table[a][b]*vectors[a][i]*vectors[b][j]
                      for a, b in product(range(3), repeat=2)) for j in D] for i in D]
            total += sum((p[i]*t[j][k] - p[j]*t[i][k])**2
                         for i, j in combinations(D, 2) for k in D)/norm
        assert total == mass**2*(h*h + 3*h + 1)
        for null in (True, False):
            mom = (1, 0, 0, 1) if null else p
            a = [[(-1)**bool(i)*delta(i, j) if i == j else 0 for j in D] for i in D]
            t = [[mom[i]*mom[j] - (0 if null else mass**2*a[i][j]) for j in D] for i in D]
            theta = sum(t[i][i]*a[i][i] for i in D)
            q = [[3*t[i][j] - theta*a[i][j] for j in D] for i in D]
            assert all(mom[i]*q[j][k] == mom[j]*q[i][k]
                       for i, j, k in product(D, repeat=3))
        samples += 1
    print(f"Boosted tensor checks: {samples} timelike examples with scalar and null controls")


@lru_cache(None)
def derivative(z, indices, n=1):
    """Derivative of |z|^(-2 n). Apply one derivative before all others."""
    if not indices:
        return Q(1, sum(x*x for x in z)**n)
    i, *tail = indices
    value = -2*n*z[i]*derivative(z, tuple(tail), n+1)
    for k, j in enumerate(tail):
        if i == j:
            value -= 2*n*derivative(z, tuple(tail[:k] + tail[k+1:]), n+1)
    return value


def prop(z, i, j):
    return (-1)**len(j)*derivative(z, tuple(sorted(i+j)))


def curl(a, b, c):
    """Each monomial appears with both ways of assigning its two legs."""
    out = [(-Q(1), (b,), (a,c)), (Q(1), (a,), (b,c))]
    for j in D:
        if b == c:
            out.append((Q(1,3), (j,), (a,j)))
        if a == c:
            out.append((-Q(1,3), (j,), (b,j)))
    return [(k,t) for k,x,y in out for t in ((x,y),(y,x))]


def pair_contractions():
    """Contract the direct edge between the two external points once."""
    y = (-2,0,0,0)
    terms = defaultdict(Q)
    for a, b in combinations(D, 2):
        for c in D:
            sign = (-1)**(int(a == 0) + int(b == 0) + int(c == 0))
            for (r,(i,j)), (s,(k,l)) in product(curl(a,b,c), repeat=2):
                terms[j,l] += sign*r*s*prop(y,i,k)
    # The remaining edge makes the two-point function. Each complete
    # contraction occurs twice when both edges have the same endpoints.
    assert sum(t*prop(y,j,l) for (j,l),t in terms.items())/2 == Q(15,8)
    return {key:t for key,t in terms.items() if t}


def midpoint(x, terms):
    left, right = (-1,-x,0,0), (1,-x,0,0)
    mid = curl(1,2,2) + curl(1,3,3)
    return Q(x,2)*sum(t*s*prop(left,j,k)*prop(right,l,m)
                      for (j,l),t in terms.items() for s,(k,m) in mid)


def wick_checks():
    terms = pair_contractions()
    coeffs = (5280, 36608, 58176, 27648, 800)
    values = []
    for x in range(1,7):
        w = midpoint(x,terms)
        value = 9*(1+x*x)**9*w/x**2
        assert value == sum(c*x**(2*j) for j,c in enumerate(coeffs))
        values.append(int(value))
    # Integral of x^(4+2j)/(1+x^2)^9 over the positive axis, divided by pi.
    def beta(j):
        return Q(factorial(4+2*j)*factorial(12-2*j),
                 2*4**8*prod(factorial(n) for n in (2+j,6-j,8)))
    radial = sum(c*beta(j) for j,c in enumerate(coeffs))
    assert Q(4,9*4**3)*radial == Q(75,128)
    print(f"Wick contractions: F(2) = 15/8 before normalization, P(1^2)...P(6^2) = {values}")
    print("Integrated Ward coefficient: 75/128 after removing pi^(-4)")


if __name__ == "__main__":
    flux_checks()
    tensor_checks()
    wick_checks()

