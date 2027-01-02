"""Rational enclosure for products with a single endpoint marker."""
from fractions import Fraction as F
from functools import lru_cache

@lru_cache(None)
def centered_log(y):
    assert F(1) <= y <= F(2)
    v = (y-1)/(y+1)
    v2,power,total = v*v,v,F(0)
    for j in range(24):
        total += 2*power/(2*j+1)
        power *= v2
    return total,total+2*power/(49*(1-v2))

def log_interval(x):
    assert isinstance(x,F) and x>0
    if x<1:
        a,b=log_interval(1/x)
        return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    y=x/(F(2)**k)
    if y<1:
        y*=2
        k-=1
    a,b=centered_log(y)
    c,d=centered_log(F(2))
    return a+min(k*c,k*d), b+max(k*c,k*d)


def case(l):
    n=2**(3*l)
    g=F(1,2**l)
    R=4/g**2-1
    Z=1/(2+g)**2 + (n-1)/(1+R)**2
    assert Z<F(1,4)
    # Real t=(1-x)/2. The normalized product is (g+2t)(1-2t/(R+1))^(n-1).
    t=(R+1-(n-1)*g)/(2*n)
    assert t==(3*g+g**4)/2 and 0<t<1
    assert 1/(g+2*t)==(n-1)/(R+1-2*t)
    # Intervals with rational endpoints for log of the true ratio.
    a,b=log_interval((2+g)/(g+2*t))
    c,d=log_interval(1-2*t/(R+1))
    low=a-(n-1)*d
    high=b-(n-1)*c
    e,f=log_interval(F(n))
    low/=f
    high/=e
    assert high-low<F(1,10**16) and low>F(1,3)
    places=10**10
    z=(low*places)//1
    assert z<low*places<=high*places<z+1
    return (3*l,z,z+1)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions execute.')
    print('n=2^N, R=4*n^(2/3)-1, marker gap n^(-1/3), p=q=1.')
    print('N    lower and upper bounds for log ratio / log n')
    for l in [6,12,24,48]:
        k,a,b=case(l)
        print('%3d   0.%010d   0.%010d' % (k,a,b))
