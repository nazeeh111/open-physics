"""Exact numerical bounds used in the cap proof."""
from fractions import Fraction as F
def r(t):return F(str(t))
def ok(a):
    if not a:raise AssertionError
def log_bounds(n):
    k=n.bit_length()-1
    def at(x):
        f=(x-1)/(x+1)
        ok(0<=f<=F(1,3))
        a=2*sum(f**(2*i+1)/(2*i+1)for i in range(25))
        return (a,a+2*f**51/(51*(1-f*f)))
    a,b=at(F(2));c,d=at(F(n,1<<k))
    return k*a+c,k*b+d
def run():
    for n,a,b in [(197,5.28,5.29),(200,5.29,5.3),(3990,8.28,8.30),(4000,8.29,8.30),(8000,8.98,8.99)]:
        s,t=log_bounds(n)
        ok(r(a)<s<=t<r(b))
    c=r(.79)
    q=r(.98)
    ok(r(.989)**2<q<r(.99)**2 and (1+r(.989))**2/(1-q)>197)
    ok(r(5.28)/(2*r(.99))>r(2.66))
    ok((r(2.66)-1)/q-c/(3*q)>r(1.42))
    ok(c/(7*q**3)<r(.13) and c/(5*q**2)<r(.17))
    ok((1-q)/(q*q*r(.97))<r(.022))
    ok(r(.97)/4*(F(1,12)-r(.022)/24)>F(1,51))
    def bound(m,t):return ((t/(2*m)-1)/2+F(3,8)/m)/q**3
    ok(bound(r(.989),r(5.3))<r(1.30))
    ok((1/q+r(.02)*r(7.15)*(r(1.30)-c/5))**2<r(1.42)*(1-r(.13)*51*r(.02)**2))
    ok(r(7.15)**2>51)
    # Bounds at delta = .001 and .0005
    m=r(.999)
    for delta,t,L in [(.001,8.3,55),(.0005,8.99,90)]:
        D=r(delta);l=r(t)
        ok(1-3*D*l/(2*m)>2*r(.493))
        g=(l/(2*m)-1)/(m*m)-c/3
        ok(1/(2*m**3)<r(.502))
        for i in (0,1):
            ok(r(.493)+r(.249)*i>L*D*(g+r(.502)*i)**2)
        ok(D*bound(m,l)<r(.01)*r(.493))
    ok(1/((r(8.99)/(2*m)-1)/(m*m)-c/3+r(.502))>r(.26))
    z=r(.9995);X=r(.032)
    ok(1-z*z<X**2 and 1-z*z<r(.001))
    ok(z*(1-z)<r(1.01)*X**2)
    for a,b in [(.01,.54),(.3,.8)]:
        ok((z-r(b))**2*r(a)>2*(r(1.01)*X)**2)
    for a,b in zip([.01,.014,.025,.05,.12,.3],[.014,.025,.05,.12,.3,2]):
        a,b=r(a),r(b)
        v=r(.54) if a<r(.3) else r(.8)
        u=max(0,1-b)
        H=sum(F(1,2*j+3)*u**(2*j)for j in range(100))-c/3
        for slope,k in [(55,r(.26)),(90,0)]:
            for w in (a,b):
                ok(H*(k+2*slope*v*w-38*w*w)>1)
    ok((1+z)**2/(1-z*z)>3990)
    ok(r(4.14)-1-c/(3*(1-X*X))>r(2.8))
    ok(1+c/(3*(1-X*X)*r(2.8))<r(1.1))
    ok(38-30*r(1.1)**2>1)
    l=r(.07)
    ok(l/(r(1.42)*z)<r(.05))
    ok((1+l*z)**2-3*l*l/c-r(.214)/40>r(1.120))
    ok(F(2,3)/40>r(.015)*(1+X)**2)
    ok(1/(1+l/(1-X*X))>r(.93))
    ok(r(.006)*r(.93)**2>=2*(1+F(1,40))/500)
    ok((r(1.42)*z)**2>=2*(1+F(1,40))/500)
    print('All rational bounds passed, including the six outer intervals.')
if __name__=='__main__':run()
