"""Dyadic cone columns, weak tails, and covariant summation by parts."""
from fractions import Fraction as Q
from math import pi
import cmath


def nearest(h, u):
    p = Q(h)
    costs = []
    centers = []
    while p >= 1:
        # Real centers; dyadically spaced even at the bottom layer.
        c = tuple((Q(j)//p + Q(1, 2))*p for j in u)
        dist = max(abs(Q(j)-k) for j, k in zip(u, c))
        costs.append((1/max(Q(1),dist),p))
        for t, c0 in centers:
            assert max(abs(i-j) for i,j in zip(c,c0)) >= min(t,p)/2
        centers.append((p, c))
        p /= 2
    costs.sort(reverse=True)
    for k in range(len(costs)):
        subset = costs[:k+1]
        r = min(p for w,p in subset)
        assert sum(w for w,p in subset[1:]) * r < 20
    return len(centers)*(len(centers)-1)//2


def derivative(n):
    # Step backwards in the line associated with an SU(2) diagonal holonomy.
    h = 1/n
    u = cmath.exp(1j*0.7*h)
    s = [cmath.exp(2j*pi*j/n) for j in range(n)]
    phi = [(1+0.1j)*v + 0.2 for v in s]
    ds = [(u*s[(j+1) % n] - s[j])/h for j in range(n)]
    dp = [(u.conjugate()*phi[j-1]-phi[j])/h for j in range(n)]
    test = sum(phi[j].conjugate()*ds[j] for j in range(n))*h
    ref = sum(dp[j].conjugate()*s[j] for j in range(n))*h
    exact = (1-0.1j)*1j*(2*pi+0.7)
    assert abs(test-ref) < 1e-11
    assert abs(test-exact) < 26*h
    assert abs(test-(1-0.1j)*1j*(2*pi-0.7)) > 1


checks = 0
for n in (16,21,33,64,119,321,1025):
    for a in range(min(n, 23)):
        checks += nearest(n, tuple((11*a+17*k)%n for k in range(4)))
    derivative(n)
print(checks, "distinct-scale center separation tests and seven dual derivative checks passed.")
