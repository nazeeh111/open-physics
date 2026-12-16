"""Exact Fourier and strip-sign controls for shifted scalar traces."""
from fractions import Fraction as F
from itertools import product
from math import comb


def chi(p,x):
    return F(1) if sum(a*b for a,b in zip(p,x))%3==0 else F(-1,2)


def discrete():
    G=list(product(range(3),repeat=3))
    zero=(0,0,0)
    checked=negative=0
    for j in range(1,14):
        g={x:F((j*sum(u*(i+2) for i,u in enumerate(x))**2)%31-15,5)
           for x in G}
        a={x:g[x]+g[tuple(-u%3 for u in x)] for x in G}
        before=[sum(chi(p,x)*a[x] for x in G) for p in G]
        negative+=sum(x<0 for x in before)
        a[zero]=sum(map(abs,a.values()))
        c={p:sum(chi(p,x)*a[x] for x in G)/27 for p in G}
        assert min(c.values())>=0
        for x in G:
            assert sum(chi(p,x)*c[p] for p in G)==a[x]
            err=27+sum(chi(p,x)*int(c[p]) for p in G)-a[x]
            assert 0<=err<=54
            checked+=1
    return checked,negative


def smooth():
    ntests=nround=0
    for m in range(1,13):
        p={j:F(comb(2*m,m+j),4**m) for j in range(-m,m+1)}
        assert sum(p.values())==1 and min(p.values())>0
        for x in range(3):
            s=sum(chi((j,),(x,))*w for j,w in p.items())
            assert s==(1 if x==0 else F(1,4**m))
            ntests+=1
        for u in range(-11,12):
            u=F(u,3)
            K={j:p[j]*(2*abs(u)+2*u*chi((j,),(1,))) for j in p}
            assert min(K.values())>=0
            for x in range(3):
                err=len(K)+sum(chi((j,),(x,))*(int(v)-v) for j,v in K.items())
                assert 0<=err<=2*len(K)
                nround+=1
    return ntests,nround


def strip():
    # At height 1/2, the quadratic and quartic strip kernel moments
    # after multiplication by pi are 1/3 and 1/15, respectively.
    for a in (F(0),F(1,17),F(1,10)):
        d=(1+a)/2
        lower=(d/3-d*(d+1)/30)/2
        assert lower==(1+a)*(17-a)/240
        assert 2**a.numerator<(1+lower)**a.denominator
    return 3


if __name__=="__main__":
    print("discrete inverse and rounding, failures without diagonal",*discrete())
    print("continuous kernels, compensated Fourier outputs",*smooth())
    print("strip sign checks",strip())
