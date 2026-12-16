"""Scalar controls for the folded bridge budget and its band limit."""
from math import exp, log, pi, sqrt, sin, fsum
from itertools import product
from fractions import Fraction as F

def potential(s,t):
    # ds + equal endpoint masses, computed piecewise.
    return (1-exp(-t))+(1-exp(t-s))+exp(-t)+exp(t-s)
count=wrong=0
for n,b,c in product(range(1,16),(0.,.3,1.,3.,10.),(.2,.6,1.3)):
    grid=[b*(j/n)**c for j in range(n+1)]
    for t in grid:
        assert abs(potential(b,t)-2)<1.e-14
    lower=2*len(grid)**2/(b+2)
    area=fsum(exp(-abs(x-y)) for x,y in product(grid,repeat=2))
    assert area>=lower-1.e-10
    wrong+=(area < 2*len(grid)**2/(1+b)-1.e-10)
    count+=1
print("exponential-kernel grids",count,"missing endpoint failures",wrong)
assert wrong

# Projection onto first sine modes of a unit Brownian bridge.
count=0
for k,m in product((3,6,12,24,42),(1,2,3)):
    s=[(i+1)/(k+1) for i in range(k)]
    f=[sin(m*pi*t) for t in s]
    J=fsum((min(t,u)-t*u)*a*b for t,a in zip(s,f)
           for u,b in zip(s,f))/(k+1)
    exact=1/(4*(k+1)**2*sin(pi*m/(2*(k+1)))**2)
    assert abs(J/fsum(x*x for x in f)-exact)<1.e-11
    if m==1:
        # A raw finite Riemann grid has a slightly larger eigenvalue.
        # One must take its limit to infer the exact continuum coefficient.
        assert exact>1/pi**2
    count+=1
print("finite bridge sine modes",count)

count=0
for K,S,L,b,p in product((1,4,9,19),range(14),range(8),(1,5,13),(9,10)):
    W=F(2*K*K,S+2)-F(2*S,p)
    if W<=0 or L*W<=2*b*S:
        assert F(S*(S+2)) >= F(K*K*L,1)/(b+F(L,p))
        count+=1
print("ratio rearrangements",count)

for p0,p1,e,m in product((1.,2.),(2.5,4.),(2.1,2.9,3.2),(.0,.125,.3,.9,1.7)):
    if p0<p1 and p0<e and m*m<e*e-p0*p0:
        r=(p0+min(p1,sqrt(e*e-m*m)))/2
        assert p0<r<p1 and sqrt(m*m+r*r)<e
print("open lower-edge boost controls passed")
