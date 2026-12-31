"""Positive rational cubature checked by moments and a power-series tail.

The proposed Gauss nodes need not be exact or even correctly rounded.
Only the asserted moment residuals and explicit polynomial majorants matter.
"""
from fractions import Fraction as R
from decimal import Decimal as D,localcontext
from functools import cache
from math import cos,pi,comb,isqrt
from collections import Counter
B=10**36
EPS=10**31
stats=Counter()

@cache
def rule(n):
    # Use decimal Newton iterations only to propose a cubature rule.
    grid=[]
    with localcontext() as ctx:
        ctx.prec=63
        for j in range(n):
            x=D(cos(pi*(j+.75)/(n+.5)))
            for k in range(14):
                u,v=D(1),x
                for i in range(2,n+1):u,v=v,((2*i-1)*x*v-(i-1)*u)/i
                derivative=n*(u-x*v)/(1-x*x)
                dx=v/derivative
                if abs(dx)<D('1e-53'):break
                x-=dx
            grid.append((int(x*B),int(B/((1-x*x)*derivative**2))))
    # From here on the calculation is exact.
    x,w=grid[-1]
    grid[-1]=(x,w+B-sum(t for u,t in grid))
    assert sum(w for x,w in grid)==B and all(abs(x)<=B and w>0 for x,w in grid)
    for j in range(2*n):
        m=sum(w*x**j for x,w in grid)
        Q=B**(j+1)
        assert abs((j+1)*m-(1-j%2)*Q)*EPS<=(j+1)*Q
    return [(x,w,[B]+[x**k//B**(k-1) for k in range(1,11)]) for x,w in grid]

@cache
def substitution(r,c,e,i,j):
    # x=(c+X)/r, y=(e+Y)/r; u=(1+x)/2, v=(1-x)(1+y)/4.
    # Return u^i v^j times the common denominator (4 r^2)^10.
    a=r+c
    b=r-c
    f=r+e
    scale=(2*r)**i*(4*r*r)**(10-i-j)
    L=[0]*(i+j+1)
    for k in range(i+1):
        for l in range(j+1):
            L[k+l]+=comb(i,k)*a**(i-k)*comb(j,l)*b**(j-l)*(-1)**l*scale
    return [(k,l,t*comb(j,l)*f**(j-l)) for k,t in enumerate(L) if t for l in range(j+1)]

def transform(A,r,c,e):
    V=[[0]*11 for _ in range(11)]
    for k,v in A.items():
        i,j=divmod(k,128)
        assert i+j<=10
        for a,b,t in substitution(r,c,e,i,j):
            V[b][a]+=t*v
    return V
def sizes(K):
    # Sum absolute coefficients at each total degree of |K|^2.
    g={}
    for A in K:
        v=[(32*i+j,x) for i,row in enumerate(A) for j,x in enumerate(row) if x]
        for a,x in v:
            for b,y in v:g[a+b]=g.get(a+b,0)+x*y
    z=[0]*41
    for k,t in g.items():z[k//32+k%32]+=abs(t)
    assert z[0]>0
    return z

def bounded(K,den,r,c,rho,t0):
    n=4
    while rho**(2*n-1)<10**27:n+=1
    nodes=rule(n)
    stats[n]+=1
    tot=0
    for x,w,powers in nodes:
        rows=[[sum(a*u for a,u in zip(row,powers)) for row in A] for A in K]
        for y,v,q in nodes:
            squared=sum(sum(a*z for a,z in zip(row,q))**2 for row in rows)
            tot+=isqrt(squared)*w*v*((r-c)*B-x)
    # Divide by B^2 for powers, B^2 for weights, B for the linear factor.
    val=R(tot,den*B**5*2*r)
    series=4*t0*(R(1,EPS)+R(1,rho**(2*n-1)))
    # Each product of rounded powers differs from the exact value by <= 2/B.
    coeff=sum(abs(t) for A in K for row in A for t in row)
    arithmetic=R(2*coeff*B+1,den*B*B)
    return val/(r*r),(series+arithmetic)/(r*r)

def integral(J,Q,r=1,c=0,e=0):
    assert r<=256 and abs(c)<r and abs(e)<r
    K=[transform(P,r,c,e) for P in J]
    den=Q**2*(4*r*r)**10
    z=sizes(K)
    # A weighted l1 majorant of g-g(0) over the two-variable power series.
    for rho in (100,80,64,48,40,32,24,20,16,14,12,10,9,8,7,6,5,4,3,2):
        if sum(t*rho**k for k,t in enumerate(z) if k)<=z[0]:
            return bounded(K,den,r,c,rho,R(1+isqrt(z[0]),den))
    terms=[integral(J,Q,2*r,2*c+i,2*e+j) for i in [-1,1] for j in [-1,1]]
    return tuple(map(sum,zip(*terms)))

def area(J,Q):
    central,error=integral(J,Q)
    assert 0<error<R(1,10**23) and central>error
    return central-error,central+error

def tests():
    if not __debug__:raise ValueError('Enable assertions')
    # Areas of a constant field and a nonconstant length equal to a polynomial.
    for P,S in [([{0:3},{0:4},{}],R(5,2)),
                ([{0:1,128:3,1:5,256:1},{},{}],R(1,2)+R(8,6)+R(1,12)),
                ([{0:1,256:-1},{128:2},{}],R(1,2)+R(1,12))]:
        lo,hi=area(P,1)
        assert lo<S<hi,(lo,S,hi)
    print('Known integrals enclosed. Orders and rectangle counts',sorted(stats.items()))
if __name__=='__main__':tests()
