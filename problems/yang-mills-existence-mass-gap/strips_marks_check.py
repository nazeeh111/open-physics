"""Exact controls for nonaligned short thermal cells."""
from itertools import product
from fractions import Fraction
from math import prod
def mul(a,b):
    return (a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3])
def power(a,m):
    r=(1,0,0,1)
    for _ in range(m): r=mul(r,a)
    return r
def adj(a): return a[0],a[2],a[1],a[3]
def tr(a): return a[0]+a[3]
T=(6,2,2,3)    # eigenvalues 7,2
rows=omissions=interpolations=0
for ell in (3,5,7,9):
    G=power(T,ell)
    F=[tuple(x if (k+i)%4 else x//2 for i,x in enumerate(G)) for k in range(4)]+[G]
    P=40*ell
    v=2*ell
    for tau in range(4*ell,20*ell,4):
        n=2*(tau//(2*ell))
        s=n*ell
        r=tau-s
        if not r: continue
        assert n%2==0 and 0<r<2*ell and P%ell==0
        Zs=tr(power(T,s))
        Ztau=tr(power(T,tau))
        assert (7**r*Zs)**tau <= Zs**tau * Ztau**r
        omissions+=7**r*Zs>Ztau
        for step in range(1,6):
            L=[F[(step*i)%5] for i in range(n)]
            A=power(T,r)
            for f in L:A=mul(A,f)
            assert tr(A)**n<=7**(n*r)*prod(tr(power(mul(f,adj(f)),n//2)) for f in L)
            rows+=1
        B=mul(F[0],adj(F[0]))
        W=lambda y: tr(power(B,y//(2*ell)))
        assert W(s)**((P-v)//(2*ell))<=W(P)**((s-v)//(2*ell))*W(v)**((P-s)//(2*ell))
        theta=Fraction(P*(s-v),s*(P-v))
        assert Fraction(1,2)<=theta<=1
        interpolations+=1
print("rows, failures without remainder cost, marked interpolations", rows,omissions,interpolations)
tests=0
for L in product((3,5,7,15,17),repeat=4):
    M=1
    S={1}
    old=Fraction(1)
    for p in L:
        S|={i*p for i in S}
        new=sorted(S)
        ratio=max(Fraction(j,i) for i,j in zip(new,new[1:]))
        assert ratio<=max(old,Fraction(p,M))
        old=ratio
        M*=p
        tests+=1
print("divisor-ratio controls",tests)
