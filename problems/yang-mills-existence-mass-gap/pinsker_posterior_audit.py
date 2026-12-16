"""Checks of odd-mark reflection covariance and multiscale losses."""
from fractions import Fraction as F

def avg_error(g,n):
    return 2*sum((n+1-k)*g(k) for k in range(1,n+1))

cnt = 0
for i in range(1,13):
    r=F(i,i+1)
    g=lambda k:(1-r)*r**(k-1)/2
    for n in range(1,31):
        assert g(n+1)**2==g(n)*g(n+2)
        assert 0 <= avg_error(g,n) <= n+1
        assert n*g(n) <= 1
        cnt += 1
# Exact saturation in an equally spaced finite Toeplitz matrix on the
# boundary of positivity. One extra point rules out the same correlations.
for n in range(1,40):
    c=lambda k:F(1,n)
    assert avg_error(c,n) == n+1
    assert avg_error(c,n+1) > n+2
# Exact conditional contraction for a remote noisy observation.
from itertools import product
for u,v,w in product(range(1,6),repeat=3):
    p=F(u,6)
    t=(F(v,6),F(w,6))
    a=(1-p,p)
    b=sum(x*y for x,y in zip(a,t))
    q1=a[1]*t[1]/b
    q0=a[1]*(1-t[1])/(1-b)
    projection=b*(q1-p)**2+(1-b)*(q0-p)**2
    truth=(1-p)*t[0]*(-p)*(q1-p)+p*t[1]*(1-p)*(q1-p)
    truth+=(1-p)*(1-t[0])*(-p)*(q0-p)+p*(1-t[1])*(1-p)*(q0-p)
    assert truth==projection
    if v==w:
        assert projection==0 and p*(1-p)>0
print(cnt, "reflection controls, 39 sharp cardinality obstructions, 125 projections")
