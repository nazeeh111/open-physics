"""Endpoint and noncommuting matrix controls for reflected-row interpolation."""
from fractions import Fraction as F
from itertools import product

def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)
def star(a): return tuple(zip(*a))
def power(a,n):
    b=((F(1),F(0)),(F(0),F(1)))
    for _ in range(n):
        b=mul(b,a)
    return b
def tr(a): return a[0][0]+a[1][1]

count=noncomm=zero=0
for p,l,r,s in product((F(0),F(1,2),F(2,3)),(1,2,3),range(12,24),(2,3)):
    T=((F(1),F(0)),(F(0),p))
    A=((F(1,l),F(1,5)),(F(-1,6),F(l,7)))
    B=mul(A,star(A))
    Z=tr(power(T,r))
    N=r//(2*s)
    def moment(j):
        return tr(mul(power(B,j),power(T,r-2*j*s)))/Z
    m=[moment(j) for j in range(N+1)]
    for j in range(1,N):
        assert m[j]**2<=m[j-1]*m[j+1]
        count+=1
    assert (tr(mul(A,power(T,r-s)))/Z)**(2*N)<=m[-1]
    noncomm+=mul(B,T)!=mul(T,B)
    zero+=p==0 and r==2*N*s
print(count,noncomm,zero)
