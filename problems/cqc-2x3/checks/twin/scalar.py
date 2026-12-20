"""Rational constants in the plane proof. Python 3.10+, no third party modules."""
from fractions import Fraction as F

def require(label, test):
    if not test:
        raise ArithmeticError(label)

def P(u):
    return 1+2*u+3*u**2+4*u**3+5*u**4

def verify():
    c0,c1,c2=F(53-5,1000)-F(202,6000),-F(404,6000),F(182,1000)-F(606,6000)
    require('averaged Hessian',c2>0 and 4*c2*c0>c1*c1)
    y=F(43,100)
    require('near case',F(34,100)**2/(10*F(34,100))<y**4 and F(32,100)*P(y)<1)
    q=F(15,16)
    x=q/(1+F(3,2)*q)
    require('large q endpoint',F(64,1000)*q*q*P(x)<x*x)
    require('far coefficient',F(46,25)**2<10*F(34,100))
    def lower(x):
        a=x*F(46,25)
        return F(1,5)+a/7+a**2/9+a**3/11
    def upper(x,t):
        q2=F(3,4)
        return t*(1-F(3,4)*t)*(1/(1-t*t/q2)-q2*(F(1,5)+(1-q2+x*x)/7))*(1+1/(10*lower(x)))
    bound=max(upper(F(i,1000),F(i+1,1000)) for i in range(340))
    require('far tangent',bound<F(34,100))
    print('far tangent <', (bound.numerator*10000//bound.denominator)+1, '/ 10000')
    r=F(93,100)
    require('cap', (1-r*r/2)*sum(r**(2*i)/(2*i+1) for i in range(31))>1)
    require('atanh series',F(981,1000)**2402/(2403*(1-F(981,1000)**2))<F(1,2**39))
    def H(q,n):
        a=sum(q**(2*i)/(2*i+1) for i in range(n))
        return a,a+q**(2*n)/((2*n+1)*(1-q*q))
    require('log 2',2*H(F(1,3),10)[0]/3>F(693,1000))
    require('log 10',2*F(9,11)*H(F(9,11),35)[1]<F(231,100))
    require('H endpoint',H(F(98,100),100)[1]<F(235,100))
    c,theta=F(79,100),F(68,100)
    X=F(34,100)
    om=F(1,10**300)
    require('rank ratio',F(1,2**1000)<om)
    require('nu bounds',F(21,79)*F(135,98)<F(37,100) and F(37,100)*X<F(13,100))
    L=F(53,1000)+F(214,1000)*(1-theta)/theta
    require('large beta',(L/X**2+F(182,1000))/c<17 and
            (L+F(182,1000)*F(6,10)**2)/c<F(66,100))
    require('small beta',1/(2*(1-F(98,100)**2)*c)+F(37,100)**2<17 and
            1/(2*c)+F(13,100)**2<F(66,100))
    for z,eps,m,b in [(701,30,141,264),(860,60,197,257),(980,150,503,674)]:
        z,e,y=F(z,1000),F(eps,1000),F(m,100)
        k=4*(1+F(1,10**10))/e
        require('spectral bound',y*y*(1-z*z)>1 and b*e*(1-z*z-4*om)>4)
        require('off-diagonal', k<650 and b+c*(650*k/(650-k)*(y+F(13,100))**2+F(66,100)*k)<1300)
    require('flag',F(99,100)*(F(1,400)-F(1,500))>2*10**19*om)
    margin=(1-10**5*om)/2**16 - F(1,10**7)-10**12*om - (F(1,10**10)+10**5*om)*18
    require('residual',margin>F(1,10**5))
    print('scalar comparisons pass')

if __name__=='__main__':
    verify()
