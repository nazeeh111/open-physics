"""Algebraic checks for the two fast weights and the stress scale."""
from fractions import Fraction as Q
from itertools import product

identities=0
for i,j in product(range(55),repeat=2):
    u,v=Q(i,7),Q(j,9)
    diff=5*u*u*v+3*v**3-((u+v)**3-u**3)
    assert diff==v*(u*u+3*(u-v)**2+v*v)/2
    assert diff>=0
    identities+=1
# Uniform constants C=2 and fixed exponent shift ≤4.
# Squaring avoids numerical roots. The allowance is absolute and
# independent of u, and the tail leaves a quarter cubic margin.
tested=0
for k in range(1,49):
    d=Q(1,2**(k+16))
    for u in [Q(0),Q(2),Q(7),Q(12),Q(1000),Q(10**8)]:
        n=4+5*d*u*u
        assert 4*n**3<=(100+d*u**3/4)**2
        tested+=1
# Faster log powers do not close with this particular probe estimate.
for p in (4,5,6,10):
    assert Q(3,2)*(p-1)>p
# Balance between n r^{-1} times the cost n on the arc and r^3.
for i in range(1,129):
    n=i*i
    r=i
    assert n*n==r**4 and 3+2*r<=5*r
    # Every shorter radius pays ≥n^{3/2} on the chord.
    for j in range(1,i+1):
        assert n*n>=i**3*j
# Tail exhaustion in integer log lengths l=k^3, K=4 and d=1/2.
stress=0
for p in range(50):
    for j in range(32,100):
        ell=j**3
        R=4*j
        assert 3*R**2>4*p
        assert -R**3+4*p*R< -36*ell
        assert 9*ell>5*(ell+R)
        stress+=1
print("cubic identities, absorption and stress controls",
      identities,tested,stress)
print("optimal exponent controls",128,4)
