"""Finite checks of changed-law collar estimates and two necessary repairs."""
from fractions import Fraction
from itertools import product
from math import exp, log

K=((3,1),(1,4))
wrong=0
for entries in product(range(2),repeat=6):
    a,b=entries[::2],entries[1::2]
    old=cross=1
    for i in range(3):
        old*=K[a[i]][b[i]]*K[b[i]][a[i]]
        cross*=K[a[i]][b[i]]*K[b[i]][a[(i+1)%3]]
    wrong+=old!=cross
    charges=Fraction(1)
    for i in range(3):
        costs=(Fraction(4,K[a[i]][b[i]])*
               Fraction(4,K[b[i]][a[(i+1)%3]]))
        assert costs>=1
        charges*=costs
    assert charges==Fraction(4**6,cross)
assert wrong>0

# For f(k)=min(k^2,n^(4/3)k^(2/3)), f(k) <= nk. Floors cannot
# automatically be charged using nk, because V=n^4 may be enormous.
cases=0
for n in (10,10**3,10**7,10**12):
    for b in (2,4,6):
        floor=n**4*exp(-b**3)
        for j in range(61):
            extra=10**(j/5)
            repaired=min((floor+extra)**2,n**(4/3)*(floor+extra)**(2/3))
            budget=4*(n*extra+n**4*exp(-2*b**3/3))
            assert repaired<=budget
            cases+=1
assert 10**12*exp(-8)>1
print("mistaken neighboring pairs",wrong,"of 64,",cases,"split-floor budgets")
