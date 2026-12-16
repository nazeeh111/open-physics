"""Finite controls of tensor exponents and short pressure subtraction."""
from fractions import Fraction as F
from math import exp, log
from itertools import product

count=0
strict=0
for p,s,t in product(range(32,160,4),range(2,15,2),[3,5,9,17]):
    n=2*(p//(2*s))
    nt=p//t
    if not nt or n<2:continue
    Q=2*s
    V=Q**3
    lam=F(p,n*s)**3 * F(p,nt*t)
    powers=1
    for j in range(3):
        transverse=p**(3-j)*Q**j
        coeff=F(8*n*s*transverse,nt*n**3)*powers
        assert coeff<=t*V*lam
        strict+=int(coeff<t*V*lam)
        powers*=F(n,2)
    assert F(8,nt*n**3)*powers*nt==1
    assert F(8,nt*n**3)*powers*nt*t*V<=t*V*lam
    count+=1

traces=0
for h1,h2,L1,L2,r in product([2,3],[F(1,3),F(2,3)],[8,10],[1,2],[F(1,3),F(1,4)]):
    v=min(r*(2*h1-2*h2),r*(L1-L2))
    es=[0,F(3,2),F(5,2)]
    w=lambda t:sum(exp(float(-t*e)) for e in es)
    # Matrix units as independent slots on the Hilbert--Schmidt output.
    m=[exp(float(-2*h1*e-L1*f)) for e in es for f in es]
    mp=[exp(float(-2*h2*e-L2*f)) for e in es for f in es]
    assert sum(a**float(r) for a in m)<=max(mp)**float(r)*w(v)*w(r*(L1-L2))+1e-12
    traces+=1

# A profile attaining a common lower limit at v may have a different
# large-time limit than the full sequence's upper profile.
def alternating(n,t):
    return 3+exp(-t) if n%2 else 1+2*exp(-t)
assert alternating(1,100)>alternating(0,1)
print(count,"rounding cases,",strict,"strict coefficients,",traces,"trace bounds, one extraction countertest passed")
