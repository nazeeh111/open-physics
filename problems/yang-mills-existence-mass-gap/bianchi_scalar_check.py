"""Low-cost finite checks of the scalar trace normalization."""
from itertools import product
from math import pi,sin,asinh,sinh,tanh,sqrt,exp,log,prod,cos


def determinant():
    cases=0
    for w,N in product((0.03,0.17,0.8,1.25),(4,5,8,10,16,24)):
        det=prod(4*sinh(w/2)**2+2-2*cos(2*pi*j/N) for j in range(N))
        assert abs(log(det)-2*log(2*sinh(N*w/2)))<1e-10
        # Divide by the actual ground eigenvalue to the Nth power.
        assert abs(N*w/2-.5*log(det)+log(1-exp(-N*w)))<1e-10
        cases+=1
    return cases


def variance():
    tests=0
    for M in (2,3,4,6,8):
        omega=[]
        for k in product(range(-M//2+(M%2),M//2+(M%2)),repeat=3):
            lam=.25/(M*M)+sum(sin(pi*i/M)**2 for i in k)
            w=2*asinh(.5*sqrt(lam))
            assert w>=(1+sqrt(sum(i*i for i in k)))/(4*M)
            omega.append(w)
        assert len(omega)==M**3
        for N in (2,3,8,24,60):
            v=sum(1/(2*sinh(w)*tanh(N*w/2)) for w in omega)/M**3
            assert v<3
            tests+=1
    return tests


def integral():
    # Bracket sum_{j>=1} 1/j^4 via a decreasing integral.
    n=100
    z=sum(k**-4 for k in range(1,n+1))
    assert z+1/(3*(n+1)**3)<pi**4/90<z+1/(3*n**3)
    return z/pi**2


if __name__=="__main__":
    print(determinant(),'cyclic determinants and ground factors')
    print(variance(),'periodic variances')
    print(integral(),'truncated radial coefficient')
