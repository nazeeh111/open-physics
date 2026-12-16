"""Positive transfer and tile controls for residual-information."""
from fractions import Fraction as F
from itertools import product

def mul(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
def tr(A): return A[0][0]+A[1][1]
def diag(a,b): return ((a,F(0)),(F(0),b))
def trans(h):
    z=F(1,3**h)
    return (((1+z)/2,(1-z)/2),((1-z)/2,(1+z)/2))
checked=bad=0
for T,m,step in product((2,4,6,8),range(2,9),range(8)):
    rem=2*(step%(T//2))
    B=trans(rem)
    norm=F(1)
    for j in range(m):
        u=1+(j*step)%5; v=1+(2*j*step)%5
        V=mul(mul(trans(T//2),diag(u,v)),trans(T//2))
        B=mul(B,V)
        norm*=F(u*u+v*v,2)
    rhs=tr(trans(2*T))**m*norm
    assert tr(B)**2<=rhs
    checked+=1
    bad+=int(tr(B)**2>norm)
assert bad>0
tiles=0
for T,k,j,q in product((2,4,6,8),range(1,9),range(2,14),range(4)):
    L=k*T
    P=4*((j*L+3)//4+q)
    a=P//L-1
    m=P//T
    assert L<=P-a*L<2*L
    assert a*k<=m
    assert F(a*L,m*T)*F(a*L,P)**3==F((a*L)**4,m*T*P**3)
    tiles+=1
print("HS, omitted W failures, tilings",checked,bad,tiles)
