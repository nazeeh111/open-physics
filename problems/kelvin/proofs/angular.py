"""Check the strengthened trace bound with an angular extension on the ball."""
from fractions import Fraction as F
from lower import sqrt_up,pi_lower,cube,radial,C,K
from math import isqrt
D=F(1,250)
h=F(77,125)
q=4
def cost(delta=D,N=10000):
    # All endpoint expressions are increasing in B or the boundary part,
    # so bound them independently on each bin.
    a=4*K*sqrt_up(F(1,3))
    extra=h*delta*((sqrt_up(F(6))+2)*C+1)
    A=sqrt_up(2+q*q*h*h/6)
    top=0
    for j in range(N):
        v=delta*(j+1)/N;t=delta*(N-j)/N
        def phi(b):return 2*v/3+sqrt_up(b*v+4*v*v/9)
        val=(a*phi(F(2,3))+A*phi(F(2,2*q+3))+q*h*v/6
             +2*sqrt_up(2*t*(1+delta))+(2+q*h/2)*t+extra)
        top=max(val,top)
    return top
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    import lower
    assert (C,K,h)==(F(9,2),F(233,100),lower.h) and cube()>0
    m=radial();u=cost()
    print('radial envelope upper',m)
    print('sphere lower',h-m,'upper cost',u)
    assert h-m>u
    print('separation (down, 1e-9)',10**9*(h-m-u)//1)
    k=F(48553,10000)
    assert (1+D)**3*36*pi_lower()>k**3
    print('relative deficit at least',D,'full unit-cell lower bound greater than',k)
