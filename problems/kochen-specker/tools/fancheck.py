"""Independently prove the tangent checks with rational intervals for cosines.
No directed grid arithmetic, arcsine series or shared numeric code.
"""
from fractions import Fraction as R
from math import isqrt
from lens import cos_bound,acos_range
if not __debug__:raise SystemExit('Use assertions.')
D=10**19
def roots(l,h):
    def floor(x):return isqrt(x.numerator*D*D//x.denominator)
    a=R(floor(l),D);b=R(floor(h)+1,D)
    assert a*a<=l<=h<=b*b
    return a,b
class Box:
    def __init__(self,a,b):self.a=a;self.b=b;assert a<=b
    def __neg__(self):return Box(-self.b,-self.a)
    def __add__(self,x):return Box(self.a+x.a,self.b+x.b)
    def __sub__(self,x):return self+-x
    def __mul__(self,x):return Box(min(self.a*x,self.b*x),max(self.a*x,self.b*x))
    def __rmul__(self,x):return self*x
    def below(self,x):assert self.b<x,(float(self.b),float(x))
    def above(self,x):assert self.a>x,(float(self.a),float(x))
P,Q=acos_range(R(0),R(0))
def both(x):
    # x in quarter turns. cos(pi*x/2) determines both the value
    # cos(2 asin(sin(pi*x/4)/sqrt(2))) and the squared derivative.
    assert 0<x<=1
    if x==1:c=d=R(0)
    else:
        c=cos_bound(Q*x)[0];d=cos_bound(P*x)[1]
    i,j=acos_range((1+c)/2,(1+d)/2)
    value=Box(i/(2*Q),j/(2*P))
    derivative=Box(*roots((1+c)/(4*(3+c)),(1+d)/(4*(3+d))))
    return value,derivative
def aggregate(u):
    f,g=both(R(2)/u)
    return u*f-Box(R(2,3),R(2,3)),f-g*(R(2)/u)
def check():
    a=R(17789,10**6);b=R(6658,10**6)
    q,r=aggregate(3);q.below(a+b);r.above(b)
    x,y=aggregate(4);x.below(a+2*b);y.below(b)
    aggregate(R(5,2))[0].below(a+b/2)
    v,w=aggregate(R(37,10));w.below(b)
    (2*q+v-w*R(7,10)).below(3*(a+b))
    def tangent(point,terms,cap):
        constant=Box(R(-4,3),R(-4,3))
        change=Box(0,0)
        for mult,intercept,slope in terms:
            f,g=both(intercept+slope*point)
            constant+=mult*f;change+=mult*slope*g
        for end in (0,1):(constant+change*(end-point)).below(cap)
    tangent(R(54267,10**5),[(2,0,1),(1,1,-1),(4,R(3,4),-R(1,4))],R(55551932,10**9))
    tangent(R(59826,10**5),[(2,0,1),(3,R(2,3),-R(1,3)),(2,1,-R(1,2))],R(53903985,10**9))
    (6*both(R(1,2))[0]-Box(1,1)).below(R(46657161,10**9))
    assert R(55551932,10**9)<2*a+3*b and 33*a+62*b<1
    print("Independent cosine comparisons passed, including both ends of all tangents.")
if __name__=='__main__':check()
