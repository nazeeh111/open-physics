"""Rational checks for a gradient reserve and the low-frequency translation estimate."""
from fractions import Fraction as F
from lower import pi_lower
from math import factorial as fac
from tip import root,ONE
def up(x):return root(F(x))+F(1,ONE)
def check():
    # Pressure coordinate in Jeong's locked jet table, plus the radius of the solution ball.
    coeff=['0x1.5461b79eb4f51p-3','-0x1.bcdd660153fb3p-57','-0x1.b3ebca36fd28ep-111','-0x1.3cd1e23d71bd6p-165']
    p=sum(F(float.fromhex(x)) for x in coeff)
    assert abs(p)+F(5,10**8)<F(17,100)
    # atan(1/3) not needed. Use Machin lower bound and cos to enclose the angle.
    u=F(123096,100000)
    assert sum((-1)**i*u**(2*i)/fac(2*i) for i in range(9))<F(1,3)
    B=F(17,100)**2*12+2*(276*u-108*pi_lower())
    assert B<F(126,100)
    # Cubic moments of the normals. A direct cap on the largest squared component.
    a=F(111,1000);b=F(176,1000)
    assert (2+a)**2/(5*(1+a*a))<F(89,100)
    assert (2+b*up(2))**2/(6*(1+b*b))<F(83,100)
    assert (10*2*F(89,100)*F(11,100)+7*2*F(83,100)*F(17,100))/6>F(1,2)
    # Relative material perturbation and pressure bounds are hypotheses in the note.
    R=F(102,100);K=F(16,1000);eta=F(564,1000);m=F(549,1000)
    assert K>F(11,7)/100
    assert F(1,2)/eta+F(32,100)/(m*7)<F(971,1000)
    pmax=F(71,10);D=F(1,2)
    # For fixed translation mass P, ratio decreases in D, then is fractional linear in P at D=1/2.
    assert pmax/(2*eta)>F(32,100)/m and F(7)/(2*eta)>F(32,100)/m
    assert ((F(7)/2-D)/eta+F(32,100)/m)/(7-D)<F(955,1000)**2
    assert ((pmax/2-D)/eta+F(32,100)/m)/(pmax-D)<F(955,1000)**2
    # Flux control. w_e and w_o use the two inversion parities.
    geom=up(96)*R/(8*(1-(K*R)**2/2))
    assert geom<F(126,100) and geom*R/2<F(65,100)
    assert up(12)*R+up(8)*R*K*(F(126,100)+F(65,100)*K)<F(37,10)
    assert F(37,10)**2/m<25
    assert F(126,100)*up(1/m)<F(171,100) and F(65,100)*up(1/m)<F(88,100)
    assert 2*up(1/(eta*m))<F(36,10)
    assert up(pmax/eta+F(42,100)/m)<F(367,100) and up(pmax)<F(267,100)
    assert up(1/m)<F(135,100)
    xy=F(36,10)+2*F(367,100)*F(171,100)
    zy=2*(F(267,100)*F(171,100)+F(135,100))
    assert xy**2+zy**2<F(201,10)**2
    assert 2*F(88,100)*(F(367,100)+F(267,100)/2)<9
    assert F(45,1000)-34*K**2-F(201,10)**2*K**2/(4*F(19,20))>F(4,1000)
    assert 1-25*K**2-F(19,20)>F(4,1000)
    # r² M(w+Ta/r) <= 4 (X²+Y²+Z²) by b orthogonal to theta.
    assert 2*K**2/m+2*pmax*K**2*(F(171,100)**2+(K*F(88,100))**2)<4
    print('pressure upper 0.17, total squared curvature below 1.26')
    print('transverse interaction ratio below 0.955, mass coefficient >= 0.001 r^2 on 0 < r <= 0.016')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    check()
