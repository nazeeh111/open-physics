"""Integer box and scale controls for the sparse-pinning lower bound."""
from fractions import Fraction as F
from itertools import product

def search(B,H,R):
    # Integer B represents the permitted unrounded box volume.
    def size(l):
        return l*min(l,H)**2*min(l,R)
    lo,hi=1,B+1
    while hi>lo+1:
        mid=(lo+hi)//2
        if size(mid)<=B:
            lo=mid
        else:
            hi=mid
    assert size(lo)<=B<size(lo+1)<=16*size(lo)
    return lo

def boxes():
    count=0
    cases=set()
    for k,t,r in product(range(4,57),range(5),range(7)):
        beta=2**(4*k)
        H=2**(k+t*k//3)
        R=2**(r*k//2)
        B=beta//(4*k)
        l=search(B,H,R)
        assert l**4*16>=B
        assert l <= 2**(2*k)//(4*k)
        assert l<=H**2*R
        cases.add((l>H,l>R))
        count+=1
    assert len(cases)>=3
    return count,len(cases)

def scales():
    count=0
    for a,b in product((F(i,100) for i in range(25,125)),(F(i,100) for i in range(0,100))):
        J=F(2,5)
        assert 2*a-J >= F(1,10)
        assert 2*J<=1 and 5*J/2-b<=1
        assert 2*a+J>=2*J
        assert 2*a+J/2+b>=3*J/2+b
        # Contribution H^-2/(R sqrt(u)) at u=beta^-1.
        assert 2*a+b>=F(1,2)
        count+=1
    return count

if __name__=="__main__":
    print("box scales and clipping regimes",boxes())
    print("heat and mass powers",scales())
