"""Rational enclosure for the time-shift curve in the pressure test."""
from fractions import Fraction as Q
from functools import lru_cache

UNIT = 1 << 74
a = Q(2,9)
d = (1+a)/2
c = Q(7,30)
e = Q(59,90)


def upper_scaled(x):
    return -((-x.numerator*UNIT)//x.denominator)


def power_bounds(x,exponent):
    """Return rational bounds for x^exponent using integer powers only."""
    assert x>0 and exponent>0
    k,n=exponent.numerator,exponent.denominator
    b=(x.numerator**k*UNIT**n)//(x.denominator**k)
    hi=1<<((b.bit_length()+n-1)//n)
    while True:
        y=((n-1)*hi+b//(hi**(n-1)))//n
        if y>=hi:
            assert hi**n<=b<(hi+1)**n
            return Q(hi,UNIT),Q(hi+1,UNIT)
        hi=y


@lru_cache(maxsize=None)
def endpoint(x):
    z=(1-x*x)/(1+x*x)
    h=Q(1,2)-c/(z+Q(1,2))
    t=h+e*z
    D=h*h+2*h*e*z+e*e
    assert D==t*t+e*e*(1-z*z)
    T=2/(1+x*x)*(e+c/((z+Q(1,2))*Q(3,2)))
    assert 1-t==T*x*x and 0<D<=1
    lo,hi=power_bounds(1/D,d)
    A=(hi-1)/(1-D) if D<1 else d
    return z,h,t,D,lo,hi,A


def bound(n):
    left=right=0
    for i in range(n):
        x0,x1=Q(i,n),Q(i+1,n)
        z0,h0,t0,D0,m0,M0,A0=endpoint(x0)
        z1,h1,t1,D1,m1,M1,A1=endpoint(x1)
        assert h0>=h1 and t0>=t1 and D0>=D1
        # T=(1-t)/x² is positive. U=(1-D)/x² = T(1+t)-4e²/(1+x²)².
        Tl=2/(1+x1*x1)*(e+c/((z0+Q(1,2))*Q(3,2)))
        Th=2/(1+x0*x0)*(e+c/((z1+Q(1,2))*Q(3,2)))
        Uh=Th*(1+t0)-4*e*e/(1+x1*x1)**2
        assert Uh>=0
        # B(D)=(D^(-d)-1)/(1-D) grows as D decreases, by convexity.
        G=Uh*A1-Tl*m0
        left+=upper_scaled((1-(x0 if G>=0 else x1)**2)*G/2)
        # Side substitution x=1/|w|; the resulting cap is nondecreasing.
        S=Q(1,2)-c*Q(1,2)*x1*x1/(1-Q(3,4)*x1*x1)
        assert S>=Q(1,30)
        right+=upper_scaled(power_bounds(1/S,a)[1]-1)
    return left,right,n*UNIT


if __name__=="__main__":
    for n in (256,512,1024):
        x,y,z=bound(n)
        print(n,x,y,z, 'sum upper',float(Q(x+y,z)), flush=True)
    assert 1000*(x+y)<-z
