"""Arithmetic controls for the two-reflection obstruction.

All checks use the standard library.  Rational identities test the Fourier
normalization, pole residues, geometric ratios and off-grid diagonal loss.
They do not instantiate the continuum comparison hypotheses.
"""
from fractions import Fraction as F
from itertools import product


def triangle(u, x):
    # Integral against 1/(pi p^2) over R of (1-cos(pu))*cos(px).
    # Use the elementary transform of 1-cos(pc), with integral |c|.
    return (abs(u+x)+abs(u-x))/2-abs(x)


def pole(z):
    return F(2, 3)*z/(z+1)+F(7, 3)*z/(z+4)


def phase(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


tri = 0
for i, j in product(range(1, 13), range(-40, 41)):
    u, x = F(i, 5), F(j, 13)
    assert triangle(u, x) == max(0, u-abs(x))
    assert triangle(u, x) == triangle(u, -x)
    tri += 1

# A nontrivial two-pole example of the convergent-series construction,
# at fixed temporal frequency one. Both new residues are positive.
for u, r in [(F(1, 2), F(7, 12)), (F(2), F(1, 6))]:
    assert pole(-u) == -1
    deriv = F(2, 3)/(1-u)**2+F(28, 3)/(4-u)**2
    assert 1/(u*deriv) == r > 0
for j in range(1, 121):
    z = F(j, 19)
    f = pole(z)/(z*(1+pole(z)))
    assert f == F(7, 12)/(z+F(1, 2))+F(1, 6)/(z+2)
    assert f != F(7, 12)/(z+F(1, 2))-F(1, 6)/(z+2)

# A positive time-cone measure supported at (1,+/-1) has spatial
# cosine kernel after the average. All distinct tested phases violate
# the spatial determinant although the time representation is exact.
angles = [phase(F(i, 52)) for i in range(1, 18)]
reject = 0
for i, a in enumerate(angles):
    for j, b in enumerate(angles):
        det = times(a, a)[0]*times(b, b)[0]-times(a, b)[0]**2
        assert det == -(a[1]*b[0]-a[0]*b[1])**2
        assert (det < 0) == (i != j)
        reject += int(det < 0)

# The Riemann compression uses all ordered pairs, with the equal-time
# diagonal charged at O(1/N), independently of its off-diagonal values.
for n in range(1, 42):
    h = [F(1, 2)**i for i in range(n)]
    pairs = sum((1 if a == b else h[abs(a-b)]) for a,b in
                product(range(n),repeat=2))
    shifted = sum((-3 if a == b else h[abs(a-b)]) for a,b in
                  product(range(n),repeat=2))
    assert (pairs-shifted)/F(n*n) == F(4,n)

# Arbitrarily sparse large jumps in a nondecreasing sequence leave the
# original support inequality true after regularization. The triangular
# lower estimate pays the original weights, not their regularization.
for jump in (2, 5, 16, 33, 64):
    L = [F(1+int(i>=jump)*10**jump+i*i) for i in range(70)]
    smooth = [L[0]]
    for x in L[1:]:
        smooth.append(min(x,F(3, 2)*smooth[-1]))
    assert sum(1/x for x in smooth) <= 3*sum(1/x for x in L)
    assert all(a <= b for a,b in zip(smooth,L))
    for m in range(1,len(L)):
        earlier = sum(4**n/smooth[n]**2 for n in range(m))
        assert earlier <= F(9,7)*4**m/smooth[m]**2
        assert smooth[m-1] <= smooth[m] <= F(3, 2)*smooth[m-1]

# Endpoint error in the angular cone would destroy the uniform lower
# mass on high dyadic shells. Check the bound after choosing R*a>=4.
shells=0
for a in (F(1,16),F(1,7),F(1),F(5)):
    for n in range(16):
        R=2**n
        if R*a>=4:
            assert (R-2/a)/(2*R) >= F(1,4)
            shells+=1

print("triangular Fourier identities",tri)
print("two positive pole residues, 120 partial fractions and wrong-sign controls")
print("spatial reflection failures without the second hypothesis",reject)
print("equal-time diagonal controls",41)
print("irregular minorant scales",5*69,"angular shell lower bounds",shells)
