"""Rigorous enclosures of the sharp one- and two-neighbour shares.
All real arithmetic uses directed rounding on an integer grid.
"""
from math import isqrt
if not __debug__:raise SystemExit('Enable assertions.')
S=10**42
def ceil(a,b):return -((-a)//b)
class Interval:
    def __init__(self,a,b=None):
        self.l=a;self.h=a if b is None else b
        assert isinstance(a,int) and isinstance(self.h,int) and self.l<=self.h
    def __repr__(self):
        return f'[{self.l}, {self.h}] / 10^42'
    def __neg__(self):return Interval(-self.h,-self.l)
    def __add__(self,o):
        o=as_i(o)
        return Interval(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __sub__(self,o):return self+-as_i(o)
    def __rsub__(self,o):return as_i(o)+-self
    def __mul__(self,o):
        o=as_i(o)
        T=[x*y for x in (self.l,self.h) for y in (o.l,o.h)]
        return Interval(min(T)//S,ceil(max(T),S))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=as_i(o)
        assert o.l>0 or o.h<0
        return self*Interval(S*S//o.h,ceil(S*S,o.l))
    def __rtruediv__(self,o):return as_i(o)/self
    def sqrt(self):
        assert self.l>=0
        return Interval(isqrt(self.l*S),isqrt(self.h*S)+1)
def as_i(x):
    if isinstance(x,Interval):return x
    assert isinstance(x,int)
    return Interval(x*S)
def sqrt(x):return as_i(x).sqrt()
def atan(x):
    # Halve the angle three times using the tangent half-angle formula.
    v=as_i(x);angle=as_i(0)
    for _ in range(3):v=v/(1+sqrt(1+v*v))
    assert 5*max(abs(v.l),abs(v.h))<=S
    u=v
    for j in range(36):
        angle+=u/(2*j+1)
        u=-u*v*v
    assert 5**73>S
    return 8*(angle+Interval(-1,1))
def asin(x):
    return atan(x/sqrt(1-x*x))
PI=16*atan(as_i(1)/5)-4*atan(as_i(1)/239)
t=sqrt(2)/2
def root():
    def f(a):return 4*a**3-a*S*S-S**3
    l=3*S//4;r=4*S//5
    assert f(l)<0<f(r)
    while l+1<r:
        m=(l+r)//2
        if f(m)<0:l=m
        else:r=m
    assert f(l)<0<f(r)
    return Interval(l,r)
def two():
    s=root();c=sqrt(1-s*s)
    assert s.l>t.h
    def primitive(z,zero=False):
        h=(z-s*t)/(c*t)
        theta=asin(h)
        u=h/(1+sqrt(1-h*h))
        f=as_i(0) if zero else PI/2-2*asin((t-s*z)/(c*sqrt(1-z*z)))
        return z*f-2*t*theta-2*atan(((1-s*t)*u-t*c)/(s-t))+2*atan(((1+s*t)*u+t*c)/(s+t))
    low=s/(sqrt(2)+c)
    return (primitive(t)-primitive(low,True))/(2*PI)
def one():
    angle=PI/2-asin(sqrt(2)-1)
    lens=1-(1+sqrt(2))*angle/PI
    return 1-t-2*lens
def certify():
    h=two();k=one();u=1-t;g=1-3*u
    print('s',root())
    for name,I in [('cap',u),('gap',g),('one',k),('two',h)]:print(name,I)
    assert 29289321881345*S<10**14*u.l<10**14*u.h<29289321881346*S
    assert g.h*10**6<121321*S
    assert k.h*10**5<5072*S
    assert 2237796947713*S<10**14*h.l<10**14*h.h<2237796947714*S
    assert h.h*1000000<22378*S
    print('All inequalities verified with integers.')
if __name__=='__main__':certify()
