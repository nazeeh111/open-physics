"""Exact weighted directed cycles and sign-union exponents."""
from fractions import Fraction as F
from itertools import product

K = [[F(0) if i==j else F(1,abs(i-j)**3) for i in range(3)] for j in range(3)]
top=max(sum(v*v for v in row) for row in K)
n=0
for weights in product([-3,-1,0,1,2],repeat=3):
    a=[abs(x) for x in weights]
    b2=sum(x*x for x in a)
    hs=sum(a[i]*a[j]*K[i][j]**2 for i,j in product(range(3),repeat=2))
    assert hs<=top*b2
    assert all(sum(x*v for x,v in zip(a,row))**2<=top*b2 for row in K)
    for ell in [2,3,4]:
        total=F(0)
        for w in product(range(3),repeat=ell):
            z=F(1)
            for i,x in enumerate(w):
                z*=a[x]*K[x][w[i-1]]
            total+=z
        assert total**2 <= hs**ell
        n+=1

for t in range(1,300):
    e=F(t,300)
    p=4*(-(-50//e))
    gamma=1-e/4
    assert -2*gamma-((8+4*e)/2-8+2*gamma)==-e
    ell=4*p+8/e
    assert 1+p*e/2-ell*e/4 < -1
    # Taking only one fixed small moment for the simultaneous signs fails.
    assert 1+p*e/2-4*e/4>0
print(n,'weighted cycle checks, 299 sign exponents with low-moment controls')
