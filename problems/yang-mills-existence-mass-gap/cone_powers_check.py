"""Independent checks of cone-powers.tex. The Fourier sums are numerical.

Uses the standard library. No numerical test is used as a proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, cos, exp, factorial as fac, fsum, isclose, pi, sqrt


def exact_terms():
    """Normalize the density by a radial integral and test integration by parts."""
    total=wrong=0
    for d in range(1,5):
        for j in range(8):
            b=3+j*d
            r=b-2
            # Inverse normalization divided by pi, calculated in two ways.
            conv=4*fac(2*b-1)*sum(Q((-1)**h*comb(r,h),2*h+3) for h in range(r+1))
            assert conv==2**(2*b-1)*fac(b-2)*fac(b-1)
            for p,t in product((0,1,3,7),(Q(2,3),Q(1),Q(5,2))):
                before=after=Q(0)
                for h in range(r+1):
                    deg=r+h
                    assert deg-j>0
                    coeff=comb(r,h)*(2*p)**(r-h)
                    deriv=coeff*fac(deg)//fac(deg-j)
                    before+=coeff*fac(deg)/t**(deg+1)
                    after+=deriv*fac(deg-j)/t**(deg+1-j)
                assert after==t**j*before
                wrong+=after!=before
                total+=1
    return total,wrong


def fourier_terms():
    """Direct Poisson comparison on lengths 2pi(1, 3/2, 2)."""
    L=(2*pi,3*pi,4*pi)
    reciprocal=(1.,2/3,.5)
    mult=1/3 # reciprocal cell volume
    x=(.35,-.2,.1)
    # Sum all eight choices of signs, with zero frequencies counted once.
    modes={}
    cosines=[[1]+[2*cos(xi*a*k) for k in range(1,46)] for xi,a in zip(x,reciprocal)]
    for h,k,l in product(range(46),repeat=3):
        m=36*h*h+16*k*k+9*l*l
        modes[m]=modes.get(m,0.)+cosines[0][h]*cosines[1][k]*cosines[2][l]
    radii=[(sqrt(m)/6,a) for m,a in modes.items()]
    images=[sum((xi+li*ki)**2 for xi,li,ki in zip(x,L,v))
            for v in product(range(-17,18),repeat=3)]
    tests=0
    for d,j in ((1,0),(1,1),(1,2),(1,4),(2,1),(2,2)):
        b=3+d*j
        r=b-2
        norm=1/(2**(2*b-1)*pi*fac(b-2)*fac(b-1))
        for t in (2.,2.5):
            coeff=[comb(r,h)*fac(r+h)/t**(r+h+1-j) for h in range(r+1)]
            fourier=mult*norm*fsum(a*exp(-t*p)*sum(c*(2*p)**(r-h) for h,c in enumerate(coeff))
                                    for p,a in radii)
            direct=fsum(t**j/(t*t+v)**b for v in images)
            assert isclose(fourier,direct,rel_tol=3e-6), (t,j,d,fourier,direct)
            assert abs(fourier/mult-direct)>direct
            tests+=1
    return tests


def cone_and_gap():
    # Null-ray and entropy-response calculations in dimension three.
    n=bad=0
    for a in [Q(j,8) for j in range(1,41)]:
        lhs=a*(a+1)-3*(a+1)
        assert lhs==(a+1)*(a-3)
        for r in [Q(j,16) for j in range(16)]:
            # Sign numerator of (d_t+d_v)f(t,iv) at t=1.
            tilts=1-r*r-(a+1)*(1-r)
            assert tilts==(1-r)*(r-a)
            if a>=1:
                assert tilts<0
            if 1<=a<3:
                bad+=lhs<0
            n+=1
    for P,h,g in product(range(2,25), range(25), (Q(1,1000),Q(1,8),Q(1))):
        A=P*g+h+2
        T=P+(h+1)/g
        assert 2*A-T*g==P*g+h+3
        assert h-(T-P)*g==-1
    return n,bad


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Exact energy integrals and omitted derivative failures",exact_terms())
    print("Direct vs reciprocal lattice Fourier sums",fourier_terms())
    print("Cone derivatives and negative centered differences",cone_and_gap())
    print("Exact first-energy compensation margins",23*25*3)
