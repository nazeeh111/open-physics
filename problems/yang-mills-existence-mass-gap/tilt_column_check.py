"""Finite exact controls for the regularized-column and cyclicity issues."""
from fractions import Fraction as F
from itertools import product

I = F(1), F(0), F(0), F(1)
Z = F(1), F(0), F(0), F(-1)
X = F(0), F(1), F(1), F(0)

def star(a):
    return a[0], a[2], a[1], a[3]

def mult(a,b):
    return tuple(a[2*i]*b[j]+a[2*i+1]*b[j+2]
                 for i,j in product(range(2),repeat=2))

def add(a,b,c=1):
    return tuple(x+c*y for x,y in zip(a,b))

def scale(c,a):
    return tuple(c*x for x in a)

def det(a):
    return a[0]*a[3]-a[1]*a[2]

def psd(a):
    return a==star(a) and a[0]>=0 and a[3]>=0 and det(a)>=0

def inverse(a):
    return scale(F(1)/det(a),(a[3],-a[1],-a[2],a[0]))

def square(a):
    return mult(star(a),a)

def avg(a,b,p):
    return add(scale(p,a),scale(1-p,b))

count=twrong=swrong=fwrong=0
for m in product((-1,0,2),repeat=4):
    b0=tuple(map(F,m))
    b1=mult(Z,mult(b0,Z))
    for p in (F(1,3),F(1,2),F(3,4)):
        c=avg(square(b0),square(b1),p)
        b=avg(b0,b1,p)
        t=add(I,c)
        r=inverse(t)
        s=mult(b,r)
        assert psd(r) and mult(t,r)==I and mult(s,t)==b
        assert psd(add(r,add(square(r),square(s)),-1))
        assert star(s)==mult(r,star(b))
        # Negative controls for the order of multiplication.
        if star(s)!=mult(star(b),r):
            swrong+=1
        if t!=add(I,square(b)):
            twrong+=1
        if r!=avg(inverse(add(I,square(b0))),inverse(add(I,square(b1))),p):
            fwrong+=1
        count+=1
print(count,"column controls with",twrong,swrong,fwrong,
      "failures of norm-square, adjoint order and inverse substitutions")
assert min(twrong,swrong,fwrong)>0

# C ⊕ C², vacuum in the first summand, generators 1 ⊕ X and 1 ⊕ Z.
# All word Gram values agree with the scalar representation. The second
# summand is invisible but the generators there do not commute.
assert mult(X,Z)!=mult(Z,X)
assert square(add(mult(X,Z),mult(Z,X),-1))==scale(4,I)
print("full-Hilbert-space commutation fails without a cyclicity input")

# Common and shifted slabs, b=d+M+1, d=2^20 M+1.
cases=0
for m in range(1,41):
    d=2**20*m+1
    b=d+m+1
    ell=2*(b+1)
    for dsize in range(1,17):
        period=4*((dsize*ell+3)//4)
        assert m*2**20<d and m<b-d and 2*b<ell
        assert period>=dsize*ell and period%4==0 and ell%2==0
        if dsize>1:
            assert (dsize-1)*ell+b<period-b
        cases+=1
print(cases,"strict slab controls")
