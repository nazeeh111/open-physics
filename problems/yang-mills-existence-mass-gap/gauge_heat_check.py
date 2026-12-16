"""Finite checks for Heat flow on observed links and the Wilson thermal trace.

A single SU(2) Wilson plaquette in the defining metric is a unit three-sphere
in the holonomy variable. Independent heat on four links multiplies the
effective heat time by four. The radial quadrature checks both Bochner signs,
including the density Hessian, and tests a wrong uncompensated term. Integer
and rational controls check the activation and scalar pressure calculations.
"""
from math import cos, exp, fsum, pi, sin
from fractions import Fraction as F
from itertools import product

def sphere():
    # Integrate the unit SU(2) conjugacy angle, avoiding polar chart endpoints.
    n=384
    samples=[((j+.5)*pi/n) for j in range(n)]
    values=[(cos(t),sin(t),2*sin(t)**2/n) for t in samples]
    def heat(a,t):
        u=exp(-6*t)
        A=a*u
        V=[]; C=[]; Cp=[]; wrong=[]
        for x,y,w in values:
            q=1+A*x
            phi=u*x/q
            dphi=-u*y/q**2
            ddphi=-u*x/q**2-2*u*A*y*y/q**3
            ddlog=-A*x/q-(A*y/q)**2
            # Hessian of the holonomy function lifted to the square, computed
            # by orthonormal left/right frames and mixed Lie brackets.
            tang=-u*x/q**2
            single=ddphi**2+2*tang**2
            hess=4*single+4*3*(single+2*dphi**2)
            ric=2*4*dphi**2
            curvature=16*ddlog*dphi**2
            assert hess+1.e-13>=2*ric
            V.append(w*q*phi**2)
            C.append(w*q*4*dphi**2)
            Cp.append(w*q*(2*curvature-ric-hess))
            wrong.append(w*q*(curvature-ric-hess))
        return tuple(map(fsum,(V,C,Cp,wrong)))
    count=detected=0
    for a,t in product((-.9,-.5,-.1,0.,.15,.4,.8,.95),
                       (.002,.01,.03,.075,.15,.4,.75)):
        eps=1.e-6
        v,c,r,bad=heat(a,t)
        left=heat(a,t-eps)
        right=heat(a,t+eps)
        dv,dc=[(right[j]-left[j])/(2*eps) for j in range(2)]
        assert abs(dv+c)<1.e-7*(1+c)
        assert abs(dc-r)<1.e-7*(1+abs(r))
        detected+=abs(dc-bad)>1.e-6
        count+=1
    assert detected>=25
    print("SU(2) heat quadratures",count,"incorrect Hessian factors rejected",detected)

def edge_kernel():
    # Z/2 cycle character model with independent one-edge Fourier coefficient r.
    # The orbit-averaged likelihood L2 norm squared is exactly 1+r^(2*girth).
    n=0
    for size in range(3,9):
        for r in (F(1,5),F(1,3),F(1,2),F(4,5)):
            norm=F()
            for mask in product((1,-1),repeat=size):
                value=F(1)
                for j in range(size):
                    value*=1+r*r*mask[j]*mask[j-1]
                norm+=value/F(2**size)
            assert norm==1+r**(2*size)
            n+=1
    print("finite orbit L2 checks",n)

def center_pressure():
    # Conditional expectation retained after erasure of an entire odd lift.
    n=0
    for size in range(4,40):
        for p in (F(1,17),F(2,7),F(3,5)):
            for freq in (F(1,5),F(1,3),F(1,2),F(7,8)):
                second=1
                mean=2*freq-1
                variance=second-mean**2
                # Complete activation on a single cycle recovers the label.
                outvar=(1-p**size)*mean**2+p**size*second-mean**2
                assert outvar==p**size*variance
                n+=1
    assert F(2,3)<F(7,8)**3
    for F0,D in product(range(1,41),range(41)):
        assert (F0**2<=D*(F0+2*D))==(F0<=F(2,3)*(F0+D))
    print("biased cycle masks",n,"pressure contractions",40*41)

if __name__=="__main__":
    sphere()
    edge_kernel()
    center_pressure()
