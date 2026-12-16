"""Causal change-of-frame controls and power budgets for translated slices."""
from fractions import Fraction as Q
from math import sin, cos, sqrt, log, isclose
from random import Random
from collections import Counter
R=Random(770289)
n=Counter()
def v():
    return (0.,*(R.uniform(-1.,1.) for _ in range(3)))
def add(*a):
    return tuple(map(sum,zip(*a)))
def mul(x,y):
    a,b,c,d=x
    i,j,k,l=y
    return (a*i-b*j-c*k-d*l,a*j+b*i+c*l-d*k,
            a*k-b*l+c*i+d*j,a*l+b*k-c*j+d*i)
def inv(a):
    # Keep accumulated roundoff from acting as a scalar dilation.
    return scale((a[0],-a[1],-a[2],-a[3]),1/sum(x*x for x in a))
def chain(*args):
    a=(1.,0.,0.,0.)
    for x in args:
        a=mul(a,x)
    return a
def scale(x,s):
    return tuple(t*s for t in x)
def norm(x):
    return sqrt(sum(t*t for t in x))
def dist(x,y):
    return norm(add(x,scale(y,-1)))
def exp(x):
    s=norm(x)
    return add((cos(s),0.,0.,0.),scale(x,sin(s)/s)) if s else (1.,0.,0.,0.)
def act(g,x):
    return mul(mul(g[0],x),inv(g[1]))
def advance(g,b):
    return tuple(mul(i,j) for i,j in zip(g,b))
def predictor(y,t,k,lam):
    S=1
    last=0
    terms=[]
    while S<=k:
        new=1/(lam+S**(-2))
        for j in range(1,S+1):
            if t-j>=0:
                terms.append(scale(y[t-j],sqrt(lam)*(new-last)/S))
        S*=2
        last=new
    return add(*terms) if terms else (0.,0.,0.,0.)
for k in (2,5,9,17):
    for lam in (.001,.07,.4,2.,10.):
        Y=[(0.,0.,0.,0.)]+[scale(v(),.01) for _ in range(k)]
        ph=[predictor(Y,t,k,lam) for t in range(k+1)]
        for t in range(k):
            fake=Y[:t]+[v() for _ in range(k+1-t)]
            assert predictor(fake,t,k,lam)==ph[t]
            i=1
            last=0
            terms=[]
            while i<=k:
                new=1/(lam+i**(-2))
                x=Y[t-i] if t>=i else Y[0]
                terms.append(scale(add(Y[t],scale(x,-1)),sqrt(lam)*(new-last)/i))
                last=new
                i*=2
            assert dist(ph[t+1],add(ph[t],*terms))<=1e-12
            n['predictable']+=1
        g=exp(v())
        h=gh=exp(Y[0])
        rec=[]
        for t in range(k):
            G=exp(ph[t])
            Gn=exp(ph[t+1])
            b=exp(v())
            W=exp(scale(v(),.01))
            # The new gauge at the initial layer is g, the old one identity.
            F=g if t==0 else mul(G,h)
            B=chain(inv(F),W,G,h,b)
            A=chain(F,B,inv(mul(Gn,mul(h,b))))
            assert dist(A,chain(W,G,inv(Gn)))<1e-11
            if dist(A,W)>1e-7:
                n['missing_rotation']+=1
            G0=exp(predictor(rec,t,k,lam))
            F0=g if t==0 else mul(G0,gh)
            b0=chain(inv(gh),inv(G0),inv(W),F0,B)
            assert dist(b,b0)<1e-10,(k,t,lam,dist(b,b0),norm(gh))
            rec.append(Y[t])
            h=mul(h,b)
            gh=mul(gh,b0)
            n['recovered']+=1
for j in range(90):
    X=scale(v(),2**((j%12)-2))
    Y=scale(v(),2**(-(j%7)-5))
    assert dist(mul(exp(X),exp(Y)),exp(add(X,Y)))<=2*norm(X)*norm(Y)
    n['global_rotation']+=1
for k in (2,4,7,12,31,100,401,901):
    delta=Q(1,k**2)
    m=Q(1,k**6)
    assert m*k**4==delta
    ell=log(2*k)
    assert sum(1/t for t in range(1,k+1))<=2*ell
    # Uniformly bounded true field, with nonlinear l1 error, and small
    # linear increment, including the logarithmic count.
    cost=sum(float(delta)*ell*(ell**2/t + ell**2/t) for t in range(1,k+1))
    assert cost<=4*float(delta)*ell**4
    n['power_budget']+=1
assert n['missing_rotation']>20
print(dict(n))
