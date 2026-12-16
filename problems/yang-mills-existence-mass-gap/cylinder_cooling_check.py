"""Finite controls for the cylinder entropy comparison (standard library)."""
from fractions import Fraction as F
from itertools import product
from math import asinh, atan, cos, exp, isclose, log, pi, sin, sinh, sqrt
import cmath


# Check the exact second moment on signed differences of translates.
moments=lost=0
for halfwidth, t, level, scale in product(range(1,7),range(1,20),range(1,5),range(1,4)):
    length=2*(halfwidth+t+level+1)
    def bump(x):
        y=(x+length//2)%length-length//2
        return F(max(0,halfwidth+1-abs(y)),(halfwidth+1)**2)
    def cov(u,x):
        return scale*(bump(x+u)+bump(x-u))/2 + level
    points=range(-length//2,length//2)
    f=[cov(0,x)-cov(t,x) for x in points]
    y=sum(cov(0,x) for x in points)-length*cov(0,length//2)
    assert y==scale
    assert sum(f)==0
    assert -sum(x*x*w for x,w in zip(points,f))==t*t*y
    moments+=1
    lost+=int(y!=sum(cov(0,x) for x in points))
assert lost==moments

# Signs in the logarithmic mean and canonical derivative.
kms=0
for lam,t,u,x in product((.25,.5,1.,3.),(4.,8.,10.),(.1,.25,.33),(.5,.7,1.23)):
    prob=1/(1+exp(-t*lam))
    m=(2*prob-1)/(t*lam)
    val=2*m*cos(lam*(x+u))
    deriv=-2*lam*m*sin(lam*(x+u))
    comm=2j*(2*prob-1)*sin(lam*(x+u))
    assert isclose(deriv,(1j*comm/t).real,rel_tol=1e-13)
    assert isclose(-lam*lam*val,-2*lam*lam*m*cos(lam*(x+u)),rel_tol=1e-13)
    assert not isclose(deriv,(1j*comm).real,rel_tol=.1)
    kms+=1

# Finite grid shifts and the two-strip conformal radius.
apertures=0
for a,b in product(range(1,20),range(1,20)):
    rad=(a+b)/pi*asinh(sin(pi*a/(a+b)))
    for factor in (.97,1.03):
        z=1j*rad*factor
        phase=abs(cmath.log(cmath.tan(pi*(z+a)/(2*(a+b)))).imag)
        assert isclose(phase,atan(sinh(pi*abs(z)/(a+b))/sin(pi*a/(a+b))),rel_tol=1e-12)
        assert (2*phase<pi/2)==(factor<1)
        apertures+=1

# A cosine multiplier is causal and positive on Fourier modes but does
# not have a nonnegative spatial inverse transform in dimension three.
# At the origin the solution of the radial 3d wave equation is g(t)+t*g'(t).
# For Gaussian initial data g(r)=exp(-r^2), the negative sign is explicit.
for u in (.75,1.,1.5,2.):
    assert (1-2*u*u)*exp(-u*u)<0

# A gapped finite Hamiltonian with a central operator R can have either
# sign of the variance error. In particular a central correction cannot
# be removed using commutation alone.
varcount=0
for den,k in product(range(2,15),range(1,10)):
    p=F(1,den)
    base=p*(1-p)*k*k
    for scale in (F(1,2),F(3,2)):
        error=base*((scale-1)**2+2*(scale-1))
        assert base+error==base*scale**2
        assert (error>0)==(scale>1)
        varcount+=1

# In the hard-constraint family the entropy survives despite zero limiting
# thermal curvature. Use stable logarithms after removing the largest power.
hard=0
for transverse,t,b in product((4,8,12),(4,7,10),(2,3,5)):
    length=30*transverse
    unit=log(b)
    first=(length-t)*transverse**2*unit
    other=(transverse-t)*length*transverse*unit
    assert isclose(first-other,t*transverse*(length-transverse)*unit)
    weights=[exp(-first),1.,2*exp(other-first)]
    energies=[0.,unit*transverse**2,unit*transverse*length]
    z=sum(weights)
    mean=sum(w*e for w,e in zip(weights,energies))/z
    variance=sum(w*(e-mean)**2 for w,e in zip(weights,energies))/z
    volume=length*transverse**2
    entropy=(first+log(z)+t*mean)/volume
    assert isclose(entropy,unit)
    assert t*t*variance/volume<.01*entropy
    hard+=1

print(moments,"exact second moments and",lost,"missing-antipode rejections,",
      kms,"Kubo signs,",apertures,"conformal radii,",varcount,
      "central variance errors,",hard,"hard-constraint tests")
