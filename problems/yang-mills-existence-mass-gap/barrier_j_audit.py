"""Independent rational J certificate using principal-value Chebyshev moments.

Uses Taylor bounds on dyadic subintervals of z=2s-1. Lower estimates of
the Stieltjes integral use an integrated Poisson kernel, without logarithms.
Python 3.10 or newer. Run without optimization.
"""
from fractions import Fraction
from math import comb, isqrt, lcm
from functools import lru_cache

C = (17835,5548,2068,1172,604,387,210,135,67,40,14,7)
DEG = 50
BIN = [[comb(k,j) for k in range(j,51)] for j in range(51)]
D = 1 << 96

def ceildiv(n,d):
    return -(-n//d)

@lru_cache(maxsize=None)
def stieltjes(s):
    # q=(1-sqrt(1-s))/(1+sqrt(1-s)), s=4q/(1+q)^2.
    assert 0<=s<1
    root=isqrt((D*D*(1-s).numerator)//s.denominator)+1
    q=max(0,(D*(D-root))//(D+root))
    assert 4*D*q*s.denominator<=s.numerator*(D+q)**2
    power=D
    poly=D
    N=320
    for j in range(1,N+1):
        power=ceildiv(power*q,D)
        poly-=ceildiv(2*power,4*j*j-1)
    power=ceildiv(power*q,D)
    poly-=ceildiv(power,2*N+1)
    assert poly>0
    return ((D+q)*poly)//(D-q)

def coefficients():
    # The PV integral of T_{2k}(u)/(s-u^2) over [0,1] is
    # a_k(z)+b_k(z)H(s), z=2s-1, H(s)=atanh(sqrt(s))/sqrt(s).
    scale=lcm(*(4*k*k-1 for k in range(1,49)))
    a=[[0]*51,[-2*scale]+[0]*50]
    b=[[scale]+[0]*50,[0,scale]+[0]*49]
    for k in range(1,48):
        for vectors in (a,b):
            vectors.append([2*c-d for c,d in zip([0]+vectors[-1][:-1],vectors[-2])])
        a[-1][0]+=4*(scale//(4*k*k-1))
    masses={1:2*(10**6-sum(C))}
    for j,numer in enumerate(C,1):
        masses[8*j-1]=masses[8*j+1]=numer
    assert sum(masses.values())==2*10**6
    polynomials=[]
    den=scale*2*10**6*4
    for vectors in (a,b):
        v=[0]*51
        # T_j'(u) = j U_{j-1}(u), U_{2r}=1+2 sum_{k=1}^r T_{2k}.
        for k,row in enumerate(vectors):
            weight=sum(n*d for n,d in masses.items() if 2*k<n)*(1 if k==0 else 2)
            v=[x+weight*y for x,y in zip(v,row)]
        assert v[49:]==[0,0]
        # -s(1-s)=-(1-z²)/4
        polynomials.append([-x+y for x,y in zip(v,[0,0]+v)])
    r,w=polynomials
    r[0]+=den//2+43*(den//10000)
    r[1]-=den//2
    return r,w

def child(poly,sign):
    # p((t+sign)/2)*2^50 in ascending powers t; |t|<=1.
    v=[(c*sign**k)<<(50-k) for k,c in enumerate(poly)]
    return [sign**j*sum(x*y for x,y in zip(v[j:],BIN[j])) for j in range(51)]

def upper(poly):
    return poly[0]+sum(map(abs,poly[1:]))

def certify(l,r,R,W,s0,s1,depth=0):
    # l,r are s endpoints. The polynomial variable t is centered
    # within this interval and rescaled to [-1,1].
    if r<s0 or l>s1:
        return 0,0
    if upper(W)<=0:
        h=stieltjes(l)
        if upper([D*x+h*y for x,y in zip(R,W)])<0:
            return 1,depth
    if depth>=34:
        raise AssertionError((l,r,depth))
    m=(l+r)/2
    nl,dl=certify(l,m,child(R,-1),child(W,-1),s0,s1,depth+1)
    nr,dr=certify(m,r,child(R,1),child(W,1),s0,s1,depth+1)
    return nl+nr,max(dl,dr)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    r,w=coefficients()
    for s0,s1 in ((Fraction(1,2),Fraction(2601,5002)),(Fraction(85355,100000),Fraction(2500,2501))):
        n,d=certify(Fraction(0),Fraction(1),r,w,s0,s1)
        assert n>0
        print("J(s)<-43/10000 for",s0,"through",s1,"using",n,"Taylor bounds at depth <=",d)
