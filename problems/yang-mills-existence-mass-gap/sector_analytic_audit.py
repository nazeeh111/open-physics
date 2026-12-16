"""Independent checks for the geometric and spectral constants of sector-cap."""
from math import atan, cos, exp, log, pi, sin
from fractions import Fraction as F

tested=0
for n in (1,2,4,8,16,32,64,256,1024,4096):
    r=n**0.5
    h=8*n
    theta=atan(r/h)
    rho=pi/(pi-theta)
    # w=(r+z)/(r-z) followed by w**rho maps the segment to H.
    # The image of ih has angle rho*(pi-2*theta), radius 1.
    center=rho*(pi-2*theta)
    chord_mass=theta/(pi-theta)
    assert chord_mass>theta/pi and chord_mass<=2*r/(pi*h)
    for j in range(-999,1000):
        x=r*j/1000
        w=(r+x)/(r-x)
        dw=2*r/(r-x)**2
        density=rho*w**(rho-1)*dw*sin(center)/(pi*((w**rho-cos(center))**2+sin(center)**2))
        assert density<=1/(pi*h)*(1+1e-10)
        ang=theta+(pi-theta)*(j+1000)/2000
        assert (1-cos(ang)/cos(theta))>=0.15*(ang-theta)**2
        tested+=1
    # Complement bound divided by e^{-h}, summing the first 30 terms.
    tail=sum(3*exp(n*(log(j+1)-8*(j-1))) for j in range(2,32))
    assert tail<1/8

# Chord harmonic mass exact in units of pi for rational angles.
for m in range(26,124):
    theta=F(1,m)
    # Poisson mass of the positive ray after wedge straightening.
    mass=1-(1-2*theta)/(1-theta)
    assert mass == F(1,m-1) and theta<mass<2*theta
    assert (1-2*theta) > F(1,2)
print(tested,98)
