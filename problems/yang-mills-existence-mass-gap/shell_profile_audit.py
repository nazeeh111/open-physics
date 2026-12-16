"""Independent controls for the degree-eight polarization, Fourier orientation,
endpoint cost, minimizer derivative and observable conditional norm identity."""
from fractions import Fraction as F
from itertools import product
from math import exp,pi,sqrt
from cmath import exp as cexp


def polarization():
    n = 0
    for p in product(range(-2,3),repeat=3):
        w = 0,-p[2],p[1]
        q=sum(x*x for x in p)
        v=sum(x*x for x in w)
        r = [[2*q*w[i]*w[j]-v*(q*(i==j)-p[i]*p[j])
              for j in range(3)] for i in range(3)]
        assert sum(r[i][i] for i in range(3)) == 0
        assert all(sum(row[j]*p[j] for j in range(3)) == 0 for row in r)
        assert sum(x*x for row in r for x in row) == 2*q*q*v*v
        n += 1
    return n


def aliases():
    # One Cartesian factor, with the scalar exponential divided out.
    eta, p0, t = 1.5, 0.2, 7
    k = p0 + 1/(2*eta)
    count = 0
    for a in (1,.5,.25):
        for p in (k,-k,0,1.2, 2*pi/a+k):
            walk=sum(a*exp(-(a*x)**2/(4*eta*t))*cexp(1j*(p-k)*a*x)
                     for x in range(-500,501))/sqrt(4*pi*eta*t)
            image=sum(exp(-eta*t*(p-k+2*pi*l/a)**2) for l in range(-5,6))
            assert abs(walk-image)<1e-12
            if p==k:
                assert abs(walk-1)<1e-12
            if p==-k:
                assert abs(walk)<1e-4
            if p>2*pi/a:
                assert image>.999999 and exp(-eta*t*(p-k)**2)<1e-4
            count+=1
    return count


def minimizer():
    eta,p0=0.7,0.25
    def test(m,s):
        left,right=p0,p0+1/(2*eta)
        for i in range(80):
            u=(left+right)/2
            der=(1-s)*u/sqrt(m*m+u*u)-1+2*eta*(u-p0)
            if der>0:
                right=u
            else:
                left=u
        E=sqrt(m*m+u*u)
        return (1-s)*E-u+eta*(u-p0)**2,E
    count=0
    for m in (0,0.125,1,10):
        assert abs(test(m,1)[0]+p0+1/(4*eta))<1e-12
        for i in range(1,100):
            s=i/100
            g,e=test(m,s)
            h=1e-5
            d=(test(m,s-h)[0]-test(m,s+h)[0])/(2*h)
            assert abs(e-d)<1e-8
            assert abs(e-p0-s/(2*eta))<1e-12 if m==0 else e>p0+s/(2*eta)
            count+=1
    return count


def projections():
    # Positive and non-Markov perturbations of a three-bit reversible chain.
    points=list(product((-1,1),repeat=3))
    for h in (0,F(1,10)):
        p={(x,y,z): ((1+F(1,2)*x*y)*(1+F(1,3)*y*z)+h*x*z)/8
           for x,y,z in points}
        assert sum(p.values())==1 and min(p.values())>0
        ev=lambda f: sum(v*f(*pt) for pt,v in p.items())
        assert ev(lambda x,y,z:x*z)==ev(lambda x,y,z:x*y)*ev(lambda x,y,z:y*z)+h
        # Thus setting the collar error to zero would fail when h>0.
        D=ev(lambda x,y,z:(z-F(1,3)*y)**2)
        assert 1-D==F(1,9)
    return 2


if __name__=="__main__":
    print(polarization(),aliases(),minimizer(),projections())
