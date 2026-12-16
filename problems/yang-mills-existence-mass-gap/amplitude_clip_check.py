"""Finite-dimensional dyadic clipping and Gibbs contrast controls."""
from fractions import Fraction as F
from itertools import product
from random import Random

rnd=Random(117763)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def apply(d,x):
    return [a*b for a,b in zip(d,x)]

def sq(v): return dot(v,v)
def pow2(k): return F(2)**k
def mask(v,r):
    return [int(r<=abs(x)<2*r) for x in v]
def clip(v,a,k):
    return [x if a<=abs(x)<k else F() for x in v]

checks=norms=gibbs=highfails=0
for _ in range(60):
    vals=[(-1)**rnd.randrange(2)*pow2(rnd.randrange(-8,9))
          for j in range(9)]+[F(0)]
    psi=[F(rnd.randrange(-5,6)) for _ in vals]
    bins=range(-2,3)
    v={b:[x*pow2(-b) for x in vals] for b in bins}
    z={b:[F(rnd.randrange(-5,6)) for _ in vals] for b in bins}
    zsum=sum(sq(z[b]) for b in bins)
    ztwo=sum(sq(apply(v[b],apply(v[b],z[b]))) for b in bins)
    for i in range(-6,7):
        R=pow2(i)
        pr={b:mask(v[b],R) for b in bins}
        assert max(map(sum,zip(*pr.values())))<=1
        val=sum(abs(dot(z[b],apply(v[b],apply(pr[b],psi))))
                for b in bins)
        assert val**2<=sq(psi)*min(4*R**2*zsum,ztwo/R**2)
        for b in bins:
            out=sq(apply(pr[b],apply(v[b],z[b])))
            assert R**2*out<=sq(apply(v[b],apply(v[b],z[b])))
            highfails+=int(R**2*out>sq(apply(v[b],z[b])))
        checks+=1
    k=pow2(3)
    vv={b:clip(v[b],pow2(-4),k) for b in bins}
    band=[rnd.randrange(2) for _ in vals]
    rhs=sum(sq(apply(band,apply(vv[b],psi))) for b in bins)
    total=F()
    for signs in product((-1,1),repeat=len(bins)):
        d=[sum(s*vv[b][j] for s,b in zip(signs,bins))
           for j in range(len(vals))]
        assert max(map(abs,d))<=2*k
        total+=sq(apply(band,apply(d,psi)))
        norms+=1
    assert total==2**len(bins)*rhs
assert highfails>0
# Diagonal thermal H, beta=log 2 and an arbitrary real symmetric L.
for n in range(2,10):
    for trial in range(20):
        energy=sorted(rnd.randrange(7) for _ in range(n))
        weights=[pow2(-e) for e in energy]
        g=[[rnd.randrange(-5,6) for j in range(n)] for i in range(n)]
        y=[[g[i][j]+g[j][i] for j in range(n)] for i in range(n)]
        # D=i[H,L]. Evaluate -i Tr rho [L,D], ignoring normalization.
        lhs=sum(2*weights[j]*(energy[i]-energy[j])*y[i][j]**2
                for i,j in product(range(n),repeat=2))
        rhs=sum(2*weights[j]*(energy[i]-energy[j])*y[i][j]**2
                *(1-pow2(energy[j]-energy[i]))
                for i,j in product(range(n),repeat=2)
                if energy[i]>energy[j])
        assert lhs==rhs and lhs>=0
        gibbs+=1
print("clipping, sign-sum, Gibbs identities",checks,norms,gibbs)
print("failed high-R bounds with one missing power",highfails)
