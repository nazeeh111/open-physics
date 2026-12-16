"""Finite arithmetic controls on Gevrey interpolation and critical rates."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product

# Remainder ratio for a positive interval and an exact contour radius.
assert (F(1,128)+F(1,64))/(F(1,4)-F(1,64))==F(1,10)
cnt=0
for n, q in product(range(1,17),(2,3,5,7)):
    m=q
    while m<1024*(n+1): m*=q
    nodes=[F(round(m*(F(1,2)+F(2*i-n,128*n))),m) for i in range(n+1)]
    assert all(F(31,64)<=x<=F(33,64) for x in nodes)
    assert all(y-x>=F(1,128*n) for x,y in zip(nodes,nodes[1:]))
    t=F(1,2)-F(1,128)
    coeff=[]
    for i,x in enumerate(nodes):
        z=F(1)
        for j,y in enumerate(nodes):
            if i!=j:z*=(t-y)/(x-y)
        coeff.append(z)
    assert sum(abs(a) for a in coeff)<=18**n
    for k in range(n+1):
        assert sum(a*x**k for a,x in zip(coeff,nodes))==t**k
        cnt+=1
print(cnt,"exact nested interpolation moments")

# The weight C2=18 is large relative to the ratio 1/10.
# Passing from ||D u|| to ||D^k u|| rescues summability.
assert 18*F(1,10)>1
assert 18*F(1,10)**3<1

cnt=0
for m,n in product(range(1,33),range(0,35)):
    # Coefficient of y^(n−1) in derivative of the order-(m−1) Taylor
    # moving estimate applied to G(y)=y^n.
    lhs=n*sum((-1)**ell*comb(n,ell) for ell in range(m))
    rhs=(-1)**(m-1)*m*comb(n,m)
    assert lhs==rhs
    cnt+=1
print(cnt,"moving Taylor cancellation identities")

cnt=0
for r,m in product((1,2,3,4,5),range(1,65)):
    # Integer alpha = r+1 and y_m=m^{-r}/8.
    y=F(1,8*m**r)
    z=F(1,8*(2*m)**r)
    assert m*y**m*factorial(m)**r<=m*F(1,8)**m
    assert z*(2*m)**r==F(1,8)
    cnt+=1
print(cnt,"moving Taylor bounds")
for a in range(2,8):
    # d=q^(1-a), n=q^a: critical scalar growth has exponent q.
    for q in range(2,33):
        n=q**a
        d=F(1,q**(a-1))
        assert 2*q-d*n==q
print("186 two-state critical samples")
