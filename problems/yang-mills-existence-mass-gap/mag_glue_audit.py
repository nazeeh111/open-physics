"""Independent arithmetic checks on the magnetic-plateau thermal test."""
from fractions import Fraction as F
from math import gcd


def units(q):
    return [h for h in range(1,q+1) if q%h==0 and gcd(h,q//h)==1]


shapes=off=orth=0
for q in range(2,49):
    if not(q==2 or q%2 or q%8==0):
        continue
    for d in units(q):
        k=q//d
        # Fourier inversion per axis tests the progression d^2 Q.
        for u in range(q*q):
            is_trivial=(u*d*d)%(q*q)==0
            assert is_trivial==(u%(k*k)==0)
            is_trivial_second=(u*d*d*k)%(q*q)==0
            assert is_trivial_second==(u%k==0)
            orth+=2
        # Distinguish the opposite Fourier prescription.
        if d!=k:
            assert any((u%(d*d)==0)!=(u%(k*k)==0) for u in range(q*q))
        for h in units(q):
            # Count all common lifted components on just one edge.
            cnt=sum(v%(d*d)==0 and v%((q//h)**2)==0 for v in range(q*q))
            weight=F(d**3,k**3)*cnt**6*F(q**3,h**6)
            predicted=F(d*h,gcd(d,h)**2)**6
            assert weight==predicted
            assert (weight==1)==(h==d)
            assert (weight>=64)==(h!=d)
            if h!=d:
                off+=1
            shapes+=1

# Linear and quadratic propagation constants, including the worst dyadic bound.
a=F(27,50)
b=F(54,25)
assert b==4*a
assert F(51,100)/(1-F(51,1000))<a
assert F(2,100)-F(202,10000)*F(1,10)-F(1,6)*F(1,100)>0
assert b**3/128<F(1,10)
assert 59<2*a*a*b**6<60
for j in range(9):
    x=F(1,2**(6+2**j))
    y=F(1,2**(6+2**(j+1)))
    assert 60*x*x==F(15,16)*y
    assert 65*x*x>y

# K^*K direct sum moment bound with unequal seam orientations.
cases=0
for i in range(1,7):
    for j in range(1,8):
        for k in range(1,8):
            left=(i,-j,k,i+j)
            right=(j,k,-i,i-k)
            l2=sum(x*x for x in left)
            r2=sum(x*x for x in right)
            cross=sum(x*y for x,y in zip(left,right))
            assert cross**2<=l2*r2
            assert sum(x**4 for x in left)<=max(x*x for x in left)*l2
            cases+=1
print(orth,"cyclic orthogonality tests,",shapes,"shape weights,",off,
      "incompatible divisors,",cases,"two-slab and norm controls, 9 dyadic constants")
