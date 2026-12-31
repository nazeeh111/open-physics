"""Integer interval verification of the lower estimate, independent of SciPy.

Every interval is stored with denominator Q. Taylor coefficients of order
j enclose f^(j)/j! everywhere on each panel. For k Simpson subpanels the
error on a panel of width h is at most h^5 max|f^(4)/4!| / (120 k^4).
"""
from math import isqrt
import sys

Q=10**22

def check(test,*msg):
    if not test:
        raise ArithmeticError(msg)

class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        check(l<=h,l,h)
        self.l=l
        self.h=h
    def __neg__(self): return I(-self.h,-self.l)
    def __add__(self,z):
        if type(z) is int:z=rat(z)
        if type(z) is not I:return NotImplemented
        return I(self.l+z.l,self.h+z.h)
    __radd__=__add__
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return z+(-self)
    def __mul__(self,z):
        if type(z) is int:
            return I(self.l*z,self.h*z) if z>=0 else I(self.h*z,self.l*z)
        if type(z) is not I:return NotImplemented
        p=(self.l*z.l,self.l*z.h,self.h*z.l,self.h*z.h)
        return I(min(p)//Q,-(-max(p)//Q))
    __rmul__=__mul__
    def inv(self):
        check(self.l>0,'inv',self)
        return I(Q*Q//self.h,-(-Q*Q//self.l))
    def __truediv__(self,z):
        if type(z) is int:
            check(z>0)
            return I(self.l//z,-(-self.h//z))
        if type(z) is not I:return NotImplemented
        return self*z.inv()
    def __rtruediv__(self,z):return z*self.inv()
    def sqrt(self):
        check(self.l>=0,'sqrt',self)
        return I(isqrt(self.l*Q),isqrt(self.h*Q)+1)
    def ln(self):
        check(self.l>0,'ln',self)
        return I(logpoint(self.l).l,logpoint(self.h).h)
    def __repr__(self):
        def fixed(j):
            return ('-' if j<0 else '')+str(abs(j)//10**10)+'.'+str(abs(j)%10**10).zfill(10)
        return '['+fixed(self.l*10**10//Q)+', '+fixed(-(-self.h*10**10//Q))+']'
def rat(a,b=1):
    return I(a*Q//b,-(-a*Q//b))
def logseries(u):
    # For 1 <= numerator ratio <= 2, u in [0,1/3].
    # The tail is at most 2*(1/3)^61/(61*(1-1/9)) < 1/Q.
    check(0<=u.l and 3*u.h<=Q+3)
    v=u*u
    y=rat(1,59)
    for i in range(57,0,-2):
        y=rat(1,i)+v*y
    return 2*u*y+I(0,1)
LN2=logseries(rat(1,3))
def logpoint(n):
    j=0
    m=Q
    while n<m:
        n*=2
        j-=1
    while n>=2*m:
        m*=2
        j+=1
    return logseries(rat(n-m,n+m))+LN2*j
def atanrecip(n):
    # Odd truncation length 19. First omitted term < 1/Q.
    check(n>=5 and 39*n**39>Q)
    return sum(rat((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(19))+I(-1,0)
PI=16*atanrecip(5)-4*atanrecip(239)
zero=rat(0)
one=rat(1)

class Jet:
    __slots__=('c',)
    def __init__(self,c):self.c=c
    def __neg__(self):return Jet([-a for a in self.c])
    def __add__(self,z):
        if type(z) is not Jet:
            return Jet([self.c[0]+z]+self.c[1:])
        return Jet([a+b for a,b in zip(self.c,z.c)])
    __radd__=__add__
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return z+(-self)
    def __mul__(self,z):
        if type(z) is not Jet:return Jet([a*z for a in self.c])
        return Jet([sum(self.c[j]*z.c[k-j] for j in range(k+1)) for k in range(5)])
    __rmul__=__mul__
    def inv(self):
        a=self.c
        out=[a[0].inv()]
        for i in range(1,5):
            out.append(-sum(a[j]*out[i-j] for j in range(1,i+1))*out[0])
        return Jet(out)
    def __truediv__(self,z):
        if type(z) is int:return self*rat(1,z)
        return self*z.inv()
    def __rtruediv__(self,z):return z*self.inv()
    def sqrt(self):
        a=self.c
        out=[a[0].sqrt()]
        for i in range(1,5):
            cross=sum(out[j]*out[i-j] for j in range(1,i))
            out.append((a[i]-cross)/(2*out[0]))
        return Jet(out)
    def ln(self):
        a=self.c
        b=self.inv().c
        out=[a[0].ln()]
        for i in range(1,5):
            out.append(sum(j*a[j]*b[i-j] for j in range(1,i+1))/i)
        return Jet(out)

def integrate(f,n=32,k=8):
    # Simpson on n*k subpanels. One jet bounds 4th derivatives on
    # each group of k subpanels.
    r=0
    for j in range(n):
        x=I(rat(j,n).l,rat(j+1,n).h)
        b=f(Jet([x,one,zero,zero,zero])).c[4]
        r+=max(abs(b.l),abs(b.h))
    v=f(zero)+f(one)
    m=2*n*k
    for j in range(1,m):
        v+=f(rat(j,m))*(4 if j%2 else 2)
    return v/(3*m)+I(-r,r)/(120*n**5*k**4)

T=rat(354,1000)
beta=rat(482,1000)

def testlaw(a,b,mass,k):
    c=2*(mass+T)-a-b
    m=((T-a)*(b-T)*(c-T)/T).sqrt()
    check(0<a.l<a.h+1<=T.l<b.l<c.l and c.h<2*Q)
    def left(u):
        x=a+(T-a)*u*u
        R=u*((T-a)*(b-x)*(c-x)/x).sqrt()
        return 2*(T-a)*u*(x+T-(a+b+c)+a*b*c/(x*T))/(R+m)
    def right(u):
        x=b-(b-T)*u*u
        R=u*((b-T)*(x-a)*(c-x)/x).sqrt()
        return 2*(b-T)*u*(x+T-(a+b+c)+a*b*c/(x*T))/(R+m)
    l=m*(T-a).ln()-integrate(left,k=k)
    r=m*(b-T).ln()+integrate(right,k=k)
    def trig(u):
        h=1+u*u
        x=2*u/h
        return x*x,4*(1-u*u)*(1-u*u)/(h*h*h*PI)
    def fst(u):
        z,s=trig(u)
        x=a*z
        return s*a*((b-x)*(c-x)).sqrt()/(T-x)
    def logfst(u):
        z,s=trig(u)
        return fst(u)*(T-a*z).ln()
    def logsnd(u):
        z,s=trig(u)
        x=b+(c-b)*z
        return s*(c-b)*(c-b)*z*((x-a)/x).sqrt()*(x-T).ln()/(x-T)
    psi=integrate(logfst,k=k)+integrate(logsnd,k=k)-T
    level=psi+I(max(l.l,r.l),max(l.h,r.h))
    low=-1-T.ln()
    # g_T <= (x-low)_+ below T, g_T=0 above T.
    z=low/a
    start=z.sqrt()/(1+(1-z).sqrt())
    def penalty(t):
        u=start+t*(1-start)
        z,s=trig(u)
        return (1-start)*(a*z-low)*fst(u)
    paid=integrate(penalty,k=k)
    print('a,b,c',a,b,c,'atom',m)
    print('psi',psi,'left, right corrections',l,r)
    print('level',level,'penalty bound',paid)
    return level+2*paid
def main(k=8):
    a=testlaw(rat(254,1000),rat(4749378,10**7),beta+rat(1,2),k)
    b=testlaw(rat(278,1000),rat(4457617,10**7),beta,k)
    logD=LN2+4*beta*T.ln()-2*(a+b)
    target=rat(6643,100).ln()
    print('log D',logD,'log 66.43',target)
    check(logD.l>target.h,'precision insufficient')
    print('D > 66.43 verified')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 8)
