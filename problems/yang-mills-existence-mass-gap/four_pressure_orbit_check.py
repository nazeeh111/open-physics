"""Exact edge Hessian signs and scalar remainder bounds for the tilted gauge trial."""
from fractions import Fraction as F
from itertools import product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def edge():
    trials=fail=0
    for a,b,h in product(list(product((-1,0,1),repeat=3)),repeat=3):
        # Quaternionic bracket [x,y] = 2 x cross y.
        d=tuple(u-v for u,v in zip(a,b))
        p=tuple(u+v for u,v in zip(a,b))
        val=-dot(d,cross(h,p))
        deriv=-2*dot(d,cross(h,b))
        assert val==deriv
        fail+=(-val!=deriv)
        trials+=1
    return trials,fail

def scalar():
    tests=0
    for h in (1,2,4,8,16,32):
        t=F(1,h*h)
        for i in range(501):
            x=F(i,50)
            m=max(x,t)
            d=1/(x+t)+t/(x+t)**2
            assert abs(x/m**2-d)<=2*t/m**2
            for A in (2,4,8,16):
                g=1/x if x>=A*t else F(0)
                assert abs(g-d)<=A*t/m**2
                tests+=1
        z=16/(16+t)
        for j in range(1,2*h*h+1):
            loss=1-z**j*(1+j*(1-z))
            assert 0<=loss<=(j*t)**2
            tests+=1
    return tests

def powers():
    tests=0
    for k in range(1,21):
        for i in range(k+1):
            for mult in (1,2,8):
                h=2**k
                R=mult*2**i
                r=min(R,h)
                L=10*k
                K=L+F(h,R)
                sigma2=F(r,h**5*L**5)
                delta=F(1,h**3*r)
                tau=F(1,h*h)
                rho2=sigma2*L**4*h/r
                eta2=sigma2*K*L
                assert K*r<=2*L*h
                assert rho2<=delta*r/(h*L)
                assert K*rho2<=2*delta
                assert tau*tau*K<=2*delta*L
                assert rho2*tau*tau*K*K<=4*delta*delta*L
                assert eta2<=2*rho2
                assert eta2**2/sigma2<=4*delta/L
                assert L**2*(rho2/R**2+(L**3+h*L**2/R)*sigma2)<=3*delta*L
                assert sigma2*L/tau**2<=F(1,L**4)
                tests+=1
    return tests

if __name__=='__main__':
    print('quaternion signs, reversed failures',*edge())
    print('resolvent or lazy remainder comparisons',scalar())
    print('leaf and tilt parameter schedules',powers())
