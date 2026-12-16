"""Independent checks for the finite chain comparison.

Only the Gaussian scalar integration is numerical. Matrix and cut checks
are exact rational arithmetic. The toric sign graph uses independent
advancing arrays at consecutive directed cuts.
"""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt, fsum

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def mv(a,v):
    return [sum(x*y for x,y in zip(row,v)) for row in a]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def exact_ou(rs):
    n=len(rs)+1
    k=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for i in range(n-1):
        for j in range(i+1,n):
            k[i][j]=k[j][i]=k[i][j-1]*rs[j-1]
    a=[F(1)]+[F() for _ in rs]
    b=[[F() for _ in range(n)] for _ in range(n)]
    for i,r in enumerate(rs):
        a[i]+=r*r/(1-r*r)
        a[i+1]+=1/(1-r*r)
        b[i][i+1]=b[i+1][i]=r/(1-r*r)
    h=[[a[i]*int(i==j)-b[i][j] for j in range(n)] for i in range(n)]
    assert mm(k,h)==[[int(i==j) for j in range(n)] for i in range(n)]
    u=[(1-r)/(1+r) for r in rs]
    l=sum(u); t=sum(1/x for x in u)
    assert l*t >= (n-1)**2
    v=[F(1)]*n
    x=[p+q for p,q in zip(a,mv(b,v))]
    assert sum(x)==1+t
    y=[(-1)**i*w for i,w in enumerate(x)]
    assert dot(y,mv(k,y))==sum(x)
    assert dot(x,mv(k,x))*(1+l)>=sum(x)**2
    # Arbitrary positive weights implement equality in the diagonal
    # constraint, even before optimizing over Perron directions.
    v=[F(1+(5*i+3)%9) for i in range(n)]
    bv=mv(b,v)
    prec=[c+d/w for c,d,w in zip(a,bv,v)]
    x=[p*w for p,w in zip(prec,v)]
    y=[(-1)**i*w for i,w in enumerate(x)]
    assert dot(y,mv(k,y))==dot(x,v)
    assert dot(x,v)==sum(q*q/w for q,w in zip(x,prec))
    off=[b[i][i+1]*(v[i+1]/v[i]) for i in range(n-1)]
    for i in range(n-1):
        assert off[i]*b[i][i+1]*v[i]/v[i+1]==b[i][i+1]**2
    return int((1+l)/(1+t)<l*(1+l)/(n-1)**2)

def gaussian(rho):
    # Integral Q for a scalar projection along a generalized Perron direction.
    d=1-rho; t=1+rho
    eta=d/t
    # p_s has squared norm 2*rho*d/(d+2*rho*s)^2.
    # Divide the square of p_s-p_1 by v(s) without endpoint cancellation.
    def integrand(s):
        return 2*rho*(1/(d+2*rho*s)-1/t)
    N=4096
    val=(integrand(0)+integrand(1)+fsum((4 if i%2 else 2)*integrand(i/N)
        for i in range(1,N)))/(3*N)
    assert abs(val-(eta-1-log(eta)))<1.e-8

def cut_test(n,bad):
    # Sign wall variables on a cycle. Two nearby advancing signs multiply
    # transported walls. Use base-two exponential coefficients scaled by
    # integer reciprocal amplitudes 2,1/2, with all resulting exponents integral
    # after the omitted constant terms.
    states=tuple(product((1,-1),repeat=n))
    weights={}
    for x in states:
        w=F(1)
        for i in range(n):
            # Advancing array belongs only to the inner factor after cancellation.
            a=x[i]; b=x[(i+1)%n]
            # Tilted signal 2a+g*b/2 with coefficient 2 on y.
            # Sum each independent advancing sign exactly.
            # A spatial square is needed. With an isolated edge the
            # unconstrained advancing gauge hides the wrong residual too.
            # The observable sign is on the first edge of the square,
            # with all other signs on that square fixed to one.
            # The four transported ratios have product one.
            w*=sum(F(2)**((1 if bad else 0)*(a*l*b+m+r+l*m*r)+
                           4*a+l*b+m+r+l*m*r)
                   for l,m,r in product((1,-1),repeat=3))
        # Distinct one-side weights.
        w*=F(3)**x[0]*F(5)**x[-1]
        weights[x]=w
    z=sum(weights.values())
    marg=[sum(weights[x] for x in states if x[i]==1)/z for i in range(n)]
    def fac(x):
        out=F(1)
        for q,t in zip(marg,x):out*=q if t==1 else 1-q
        return out
    return all(weights[x]/z==fac(x) for x in states)

count=0
for n,k in product(range(1,14),range(6)):
    count+=exact_ou([F(1+(k*3+5*i)%13,15) for i in range(n)])
for r in range(1,40):
    gaussian(r/40)
for n in range(3,9):
    assert cut_test(n,False)
    assert not cut_test(n,True)
print("exact OU chains",count,"scalar sharpness quadratures",39,
      "cyclic adjacent seams",6,"uncancelled controls rejected",6)
