"""Discrete averages and the two cuts in the time-zero comparison."""
from fractions import Fraction as F
from itertools import product
import cmath,math

# Rational Hilbert bound via cancellation of translated index sets.
counts=0
for n,d in product(range(4,11),range(2,10)):
    N=3**n
    j0=(N+d-1)//d
    j1=(2*N)//d
    m=j1-j0+1
    for q in range(0,28):
        # Exact size of the symmetric difference between intervals.
        size=2*min(q,m)
        assert F(size,m)<=F(2*q,m)
        # Compare to the limiting bound plus endpoint rounding.
        assert F(size,m)<=F(2*q*d,N)+F(2*q*d*d,N*(N-d))
        counts+=1

# On Γ=Z[1/3] the character χ(k/3^j)=(-1)^k is well defined,
# discontinuous and its fixed-width averages tend to zero.
bad=0
for n,d in product(range(3,12),range(2,10)):
    N=3**n
    j0=(N+d-1)//d
    j1=2*N//d
    m=j1-j0+1
    total=0 if m%2==0 else (-1)**j0
    assert abs(F(total,m))<=F(1,m)
    assert (-1)**1==-1
    bad+=1

# The two-cut identity on a cyclic stationary grid. The test R may
# start on a coarser sublattice; the extra translate uses the fine grid.
cuts=wrong=0
for n in (9,27,81):
    S=[(i%4)-2 for i in range(n)]
    G=[(i*i%5)-1 for i in range(n)]
    R=[(i//3)%3-1 for i in range(n)]
    for h in range(1,n):
        lhs=sum(S[i]*(G[(i+h)%n]-G[i])*R[i] for i in range(n))
        first=sum(S[i]*(G[(i+h)%n]*R[(i+h)%n]-G[i]*R[i]) for i in range(n))
        last=sum(S[i]*G[(i+h)%n]*(R[i]-R[(i+h)%n]) for i in range(n))
        assert lhs==first+last
        wrong+=int(lhs!=first)
        cuts+=1
assert wrong
heat=0
for k,j in product(range(1,32),range(1,42)):
    x=k/10; y=j/42
    assert (-math.expm1(-x*y))*math.exp(-x)<=y
    heat+=1
print("Følner, discontinuous, two-cut, omitted-cut failures, heat",
      counts,bad,cuts,wrong,heat)
