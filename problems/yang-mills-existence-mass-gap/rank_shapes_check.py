"""Finite exact tests of rectangular post-rank pressure implications."""
from fractions import Fraction as Q
from itertools import product

def transfer(xs,k):
    return sum(x**k for x in xs)

count=below=0
for g in range(1,8):
    for c,u,t in product((Q(2,3), Q(1,3), Q(1,7)),range(1,6),range(1,14)):
        for p in (Q(1),Q(9,10),Q(2,3)):
            x = [Q(1)]+[p]*(g-1)+[c,c*c,Q(0)]
            wt = transfer(x,t)
            assert transfer(x,t+u)-c**u*wt <= g*(1-c**u)
            count += 1
            below += wt<g
assert below
print("cooling with split labels, including W(t)<g",count,below)
count = 0
for g in range(1,9):
    for v in range(1,14):
        # Exact g-fold sector degeneracy persists on every rectangle
        def z(t):
            return Q(g) + Q(1,2)**(v*t)
        assert z(v)**2/z(2*v) > g
        assert z(8*v)>=g
        if g>=2:
            assert z(8*v)>1+Q(1,2)**(8*v*v)
        count+=1
print("strict finite-volume purity obstruction",count)
count=0
for g,n,m in product(range(1,7),range(2,16),range(2,28)):
    if m<=n or m>2*n:
        continue
    assert 2*g*n>=m
    for a in (Q(1),Q(7,8)):
        weights=[Q(1)]+[a]*(g-1)+[Q(1,3)]
        w=transfer(weights,n)
        z=transfer(weights,m)
        # Compare pressures for length n to m after dividing out
        # the top eigenvalue; also check their defect by log W(n).
        assert w**m>=z**n>=1
        # Splitting can invalidate log(g) as a uniform lower bound.
        if a<1 and g>=2:
            assert z<g
        count+=1
print("single-coordinate pressure bounds",count)
