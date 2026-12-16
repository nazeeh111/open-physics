"""Exact controls for the finite label lemma and its constants."""
from fractions import Fraction as F
from itertools import product
from math import comb
zero=(0,0,0,0)
def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def adj(A):
    a,b,c,d=A
    return a,c,b,d
def add(A,B):
    return tuple(x+y for x,y in zip(A,B))
def sub(A,B):
    return tuple(x-y for x,y in zip(A,B))
def tr(A):
    return A[0]+A[3]
def det(A):
    return A[0]*A[3]-A[1]*A[2]
def sq(A):
    return mul(A,A)
def hs(A,B):
    return tr(mul(adj(A),B))
count=indef=asym=wrong=powers=0
for a,b,c in product(range(1,5),range(4),range(1,5)):
    if b*b>a*c: continue
    K=(a,b,b,c)
    U=sq(K)
    denom=tr(sq(U))
    for mask in product(range(2),repeat=4):
        A=tuple(i*j for i,j in zip(K,mask))
        B=sub(K,A)
        p=[F(tr(mul(Z,mul(K,U))),denom) for Z in (A,B)]
        r=[F(tr(mul(sq(Z),U)),denom) for Z in (A,B)]
        plus=[F(tr(mul(mul(adj(Z),Z),U)),denom) for Z in (A,B)]
        minus=[F(tr(mul(mul(Z,adj(Z)),U)),denom) for Z in (A,B)]
        assert sum(p)==1 and all(0<=r[i]<=p[i] and r[i]**2<=plus[i]*minus[i] for i in range(2))
        eps=2*(1-sum(r))
        assert 0<=1-sum(plus)<=eps and 0<=1-sum(minus)<=eps
        C,D=mul(adj(A),A),mul(adj(B),B)
        S=add(C,D)
        E=sub(U,S)
        assert min(E)>=0 and hs(E,E)<=hs(E,U)<=eps*denom
        assert 2*hs(C,D)<=eps*denom and max(hs(C,C),hs(D,D))<=max(p)*denom
        indef+=det(E)<0
        asym+=sum(plus)!=sum(minus)
        wrong+=max(1-sum(plus),1-sum(minus))>eps/2
        G=sq(U)
        for k in range(2,9):
            G=mul(G,sq(U))
            assert F(tr(G),denom**k)<=max(p)**(k-1)+16*k*k*(max(p)+4*eps)**(k-1)*eps
            powers+=1
        count+=1
assert indef and asym and wrong
for k in range(2,129):
    assert comb(4*k,2)-k*comb(4,2)==8*k*(k-1)
    assert 2*(k-1)*(F(1,128*k*k)+F(3,8*k))<1
    for g in range(1,k+1):
        assert k+2*k*g+96*k*k<=100*k*k
print("patterns, powers, indefinite E, asymmetric errors, failed factor one",count,powers,indef,asym,wrong)
print("quadratic coefficients and boundary constants",127)
