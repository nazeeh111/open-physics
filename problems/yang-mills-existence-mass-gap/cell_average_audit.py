"""Temporal and spatial deconvolution tests with independent formulas."""
from math import exp,cosh,pi,sinh
from cmath import exp as cexp


def simpson(f,a,b,n):
    step=(b-a)/n
    value=f(a)+f(b)
    for j in range(1,n):
        value+=(4 if j%2 else 2)*f(a+j*step)
    return value*step/3


def logistic(y):
    return simpson(lambda s:cexp(1j*y*s)/(4*cosh(s/2)**2),-42,42,4000)


for x in [-9,-1.5,-.2,0,.2,1.5,9]:
    L=sinh(x)/x if x else 1
    assert abs(L*logistic(x/pi)-1)<2e-10
print("Temporal inverse passes seven logistic quadratures.")


# Set tau=1 without loss of generality, with d=3/(4 theta).
for theta in [.16,1,6]:
    d=3/(4*theta)
    q=exp(-d)
    for p in [0,.1,-.5,1,2*pi/d]:
        M=simpson(lambda u:cexp(-(1+1j*p)*u)/(1-q),0,d,2000)
        for s in [-1,1]:
            ph=cexp(-1j*s*d*p)
            inv=(1-q)*sum((q*ph)**j for j in range(512))
            total=(M if s>0 else M.conjugate())*inv*(1+1j*s*p)
            assert abs(total-1)<1e-10
        # No heat means that undoing the spatial average costs norm
        # already on a single off-diagonal matrix unit.
        if p==2*pi/d:
            assert abs(M)<.95
print("Two orientations of the spatial inverse and an unpadded failure pass.")


for k in range(301):
    u=k/30
    assert exp(-2*u)*(1+2*u*u)<=1
# The cone condition is indispensable to this scalar row bound.
assert exp(-2*.01)*(1+2*2**2)>1
print("301 row-norm bounds and the off-cone control pass.")
