#!/usr/bin/env python3
"""Exact endpoint, profile, cutoffs and lower witness tests for product inputs.
Adapted from an independent Codex review. All assertions use exact arithmetic.

The interpolation in witness() is exact. Put t=(1-v^2)/(1+v^2), e=2v/(1+v^2).
Use unnormalized gates sqrt(2) U and sqrt(2) V, input diag(1,z).
Each z_ij entry has degree at most 4 in v after clearing (1+v^2)^2
and degree at most 1 in z. Thus each statistic, multiplied by (1+v^2)^4,
has degrees at most (8,2). The same bounds apply to the proposed formulas.
A full 9 by 3 grid establishes these identities for all v,z by interpolation.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from collections import Counter

if not __debug__:
    raise RuntimeError('Run without -O or -OO')

I = range(4)
PM = (1,-1)
LABELS = list(product(I,PM))

def chi(i,j):
    return (-1)**((i//2)*(j%2)+(i%2)*(j//2))

def q(a,b):
    (k,t),(l,u) = a,b
    return t*u*chi(k,l)

def S(i,j):
    return (-1 if i==j else 1)

def hadamard(v):
    return tuple(sum(chi(i,j)*v[j] for j in I)*F(1,2) for i in I)

def frame(nu):
    mu = hadamard(nu)
    assert prod(nu)==prod(mu)==-1 and hadamard(mu)==nu
    p = [next(j for j in I if mu[i]*chi(i,j)*nu[j]<0) for i in I]
    assert sorted(p)==list(I)
    for i,j in product(I,repeat=2):
        assert mu[i]*chi(i,p[j])*nu[p[j]]==S(i,j)
    return mu,p

ODD = [v for v in product(PM,repeat=4) if prod(v)<0]

def unframe(nu,U,V,A,B):
    mu,p=frame(nu)
    return U,[V[p.index(i)] for i in I],[(p[k],s*nu[p[k]]) for k,s in A],[(l,s*mu[l]) for l,s in B]

def signs():
    for i,j,a,b in product(I,I,LABELS,LABELS):
        (k,t),(l,u)=a,b
        assert q(a,b)*chi(i^l,j^k)==t*u*chi(i,j)*chi(i,k)*chi(j,l)
    for nu in product(PM,repeat=4):
        if prod(nu)>0:
            assert sorted(map(abs,hadamard(nu)))==[0,0,0,2]
            continue
        mu,p=frame(nu)
        for i,j,(k,t),(l,u) in product(I,I,LABELS,LABELS):
            a,b=(p[k],t*nu[p[k]]),(l,u*mu[l])
            assert q(a,b)==t*u*S(k,l)
            assert mu[i]*chi(i,p[k])*a[1]==t*S(i,k)
            assert nu[p[j]]*chi(p[j],l)*b[1]==u*S(j,l)
            assert q(a,b)*chi(i^l,p[j]^p[k])==t*u*S(i,j)*S(i,k)*S(j,l)
    print("Verified 1024 original coefficients and 8192 coefficients in the odd sign coordinates")
    subsets=[v for n in range(1,9) for v in combinations(LABELS,n)]
    count=Counter()
    for A,B in product(subsets,repeat=2):
        if not all(q(a,b)==1 for a in A for b in B):
            continue
        m,n=len(A),len(B)
        count[m,n]+=1
        assert len(set(k for k,t in A))==m and len(set(l for l,u in B))==n
        if min(m,n)>=2:
            assert m==n==2
            extended=0
            for mu in ODD:
                if not all(mu[l]==u for l,u in B): continue
                nu=hadamard(mu)
                assert all(nu[k]==t for k,t in A)
                p=frame(nu)[1]
                assert {p.index(k) for k,t in A}|{l for l,u in B}==set(I)
                extended+=1
            assert extended==2
    print("All 65025 ordered nonempty support pairs, compatible counts",sorted(count.items()))
    assert count[2,2]==24

# Projections can have arbitrary multiplicities. A and B give one label per output coordinate.
# Both means in this routine are calculated directly from z_{ij}, with no operator rewriting.
def tr(A):
    return list(map(list,zip(*A,strict=True)))

def dot(u,v):
    return sum(x*y for x,y in zip(u,v,strict=True))

def mm(A,*args):
    for B in args:
        cols=tr(B)
        A=[[dot(row,c) for c in cols] for row in A]
    return A

def scale(a,X):
    return [[a*x for x in r] for r in X]

def diag(values):
    return [[F(v) if i==j else F(0) for i in range(len(values))] for j,v in enumerate(values)]

def identity(m):
    return diag([1]*m)

def direct(Y,U,V,A,B):
    G=[[mm(X,Y,tr(Z)) for Z in V] for X in U]
    R,M,N,D=0,0,0,0
    for h,a in enumerate(A):
        k,t=a
        for r,b in enumerate(B):
            l,u=b
            for i,j in product(I,repeat=2):
                R+=q(a,b)*chi(i^l,j^k)*G[i][j][h][r]**2
            if q(a,b)==1:
                T=sum(G[i][k][h][r] for i in I)*F(1,4)
                Tprime=sum(G[l][j][h][r] for j in I)*F(1,4)
                M+=T**2
                N+=Tprime**2
                D+=(T-Tprime)**2
    return R*F(1,4),M,N,D

def score(stats,s):
    R,M,N,D=stats
    return R+8*(M+N)/(s-1)-8*D/(s*s-1)

def historical():
    U=[identity(2),[[0,1],[1,0]],[[0,-1],[1,0]],diag([1,-1])]
    V=[[[int(i==p[j]) for j in range(3)] for i in range(3)] for p in [(0,1,2),(1,0,2),(0,2,1),(1,2,0)]]
    Y=scale(F(1,2),[[1,1,1],[1,0,0]])
    A,B=[(0,1),(2,-1)],[(1,1),(2,1),(3,-1)]
    stats=direct(Y,U,V,A,B)
    assert stats==(F(1,4),F(3,16),F(3,8),F(5,16))
    assert score(stats,3)-3==F(-13,16)
    print("Earlier array example recovered",stats,"and excess",score(stats,3)-3)

def poly(t):
    return 4*t*t*(2*t*t-1)*(t*t+t-1)-1

def star(t):
    return 1+4*t*(1+t)*(t*t+t-1)

def estimate():
    l,r=F(87,100),F(88,100)
    for _ in range(60):
        assert poly(l)<0<poly(r)
        m=(l+r)/2
        if poly(m)<0: l=m
        else: r=m
    assert F(87187,100000)<l<r<F(87188,100000)
    sl,sr=star(l),star(r)
    assert F(57038075288506,10**14)<(sl+4)/16<(sr+4)/16<F(57038075288507,10**14)
    assert F(5126,1000)<sl<sr<F(51261,10000)
    g=F(97,100)
    assert 0<4/(sr-1)<4/(sl-1)<g
    assert sl-4*g>1 and 2+4*g-sl<F(19,25)
    print("Root and product score",float(l),float((sl+4)/16))
    for i in range(9):
        # Identities are polynomials of degree at most 8.
        t=F(i,9)
        b=star(t)-1
        assert (4*t*t*(1-t*t)-b)*b+4*(1+t)**2==-4*(1+t)**2*poly(t)
        assert 8*t*(1-2*t*t)*b+8*(1+t)==-8*(1+t)*poly(t)
    # 2 d(alpha)^2 = 1 - 2 alpha sqrt(1-alpha^2) < 2/5.
    assert 4*l*l*(1-r*r)>F(3,5)**2
    # Cap derivative, D, and the endpoint of the eigenvalue bound in the cutoff lemma.
    w=F(2,5)
    rad=3*w*(4-w)
    assert (3*(2-w))**2<F(7,3)**2*rad
    assert rad<(8*F(24,25)-6+w)**2
    d=F(6,25)
    assert 28*d*d+14*g*d-5*g*g>0
    assert 1+g/3<F(3,2)
    d=1-w
    assert g*g+2*g*d+4*d*d<F(1883,1000)**2
    cap=w+2*g*F(24,25)+g+F(1883,1000)
    assert cap<F(5116,1000)<sl
    assert 3*w<F(11,10)**2 and (1+F(11,10))**2/16<F(28,100)
    assert (1-w)/2>g*F(28,100)
    print("Error-sum cutoff upper",cap,"and positive h lower", (1-w)/2-g*F(28,100))
    # Compare old and new root variables for the cycle, and certify all digits quoted.
    def old(s): return s**3-2*s*s-17*s+2
    def new(t): return t**3-14*t*t+47*t-26
    for i in I: assert old(i)==new(i+4)
    assert old(F(519704249,10**8))<0<old(F(519704250,10**8))
    assert new(16*F(5748151562,10**10))<0<new(16*F(5748151563,10**10))
    lower=F(5197,1000)
    upper=F(51261,10000)
    gap=lower-2-(upper-1)*(upper-2)/(lower-1)
    assert gap>F(123,1000)
    print("Cycle gap lower",gap)
    s=F(648,125)
    g=4/(s-1)
    a,d,h=F(179,500),F(64,63),F(11,5)
    gaps=[s-1-g-c for c in (a+g*(1+d+1/d),1/a+g/h,(2+g*(1+1/d+h+1/h))/2)]
    assert min(gaps)>0 and 1+4*g<s and (4+s)/16==F(574,1000)
    print("Pair upper rational margins for p, q, b+c",gaps)
    s=F(257,50)
    g,delta=4/(s-1),8/(s*s-1)
    z=F(1,8)
    u,v=F(87187,100000),F(87188,100000)
    # Bound all positive terms from below. Bound the penalty from above.
    bound=1+4*u*u*(1-v*v)+(g*(1+u)**2+2*(2*u*u-1)**2*z+
        (g*(2-v*v)-delta*(1-u*u)/2)*z*z)/(1+z*z)
    assert bound>F(5147,1000)>s and (4+s)/16==F(57125,100000)
    print("Pair lower B_s by interval substitution",bound,float(bound))

def witness(v,z,P,nu):
    t,e=(1-v*v)/(1+v*v),2*v/(1+v*v)
    d,f=t-e,t+e
    # Entries are uniformly scaled by sqrt(2).
    U=[[[d,f],[f,-d]],[[f,-d],[d,f]],[[1,-1],[1,1]],[[1,-1],[1,1]]]
    V=[U[2],U[3],U[0],U[1]]
    assert all(mm(tr(a),a)==scale(2,identity(2)) for a in U+V)
    pc=[k for k in I if k not in P]
    perm=list(P)+pc
    U=[U[perm.index(i)] for i in I]
    V=[V[perm.index(i)] for i in I]
    A=[(i,1) for i in P]
    B=[(i,1) for i in pc]
    U,V,A,B=unframe(nu,U,V,A,B)
    assert all(q(a,b)==1 for a in A for b in B)
    stats=direct(diag([1,z]),U,V,A,B)
    predicted=(4*((1+4*t*t*e*e)*(1+z*z)+2*(2*t*t-1)**2*z),
               (1+t)**2+(1+e*e)*z*z,(1+t)**2+(1+e*e)*z*z,2*z*z*e*e)
    assert stats==predicted,(stats,predicted)
    return tuple(sorted(A)),tuple(sorted(B))

if __name__=="__main__":
    signs()
    historical()
    estimate()
    for i in range(9):
        for z in [F(0),F(1,8),F(1)]:
            witness(F(i,20),z,(0,1),ODD[0])
    print("Direct z-array witness polynomial identity passed on unisolvent 9 x 3 grid")
    supports=set()
    for P in combinations(I,2):
        for nu in ODD:
            for z in [F(0),F(1,8)]:
                supports.add(witness(F(1,4),z,P,nu))
    assert len(supports)==24
    print("All 6 supports in all 8 odd frames, product and rank two, covered all 24 compatible two-by-two supports")
