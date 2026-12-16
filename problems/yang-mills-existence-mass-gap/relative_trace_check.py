"""Exact algebra and scalar checks for Relative decay of the stress trace.

These controls do not construct a gauge theory or verify an infrared estimate.
Run with an ordinary, unoptimized Python 3 interpreter.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, isclose, log, pi, sqrt
from cmath import sqrt as csqrt


def polarizations():
    for k in range(1, 102):
        z = F(k, 101)
        v = 1 + 2 * (1/z - 1)
        scalar = (2+v*v)/3
        spin = 3+2*v+v*v-scalar
        for a,b,s,d in [(-4,4,scalar,8*z-4),(4,8,spin,0)]:
            p = z*z+(a*z+b)/3
            assert p == s*z*z
            assert 2*(1-z)*(2*z+F(a,3))-p == -5*z*z+d <= 0
    print("Both projector weights and derivative numerators agree at 101 rational masses.")


def barrier():
    for d in [1, 9, 10**4]:
        for x,y in product([0,1,2], [d,2*d,100*d]):
            assert csqrt(complex(x,y)**2+d*d).real <= 2*sqrt(1+d)
        for x,y in product([3,7,500], [0,1,d,d*d]):
            assert csqrt(complex(x,y)**2+d*d).real <= sqrt(x*x+d*d)+1e-10
    theta = exp(-5*pi)
    for a,b,L in [(3.,.2,4.),(2.06,.01,12.),(4.,.4,6.)]:
        A = a*L*(1-b)/sqrt(L*L+(1-b)**2)
        c = (A-2)/4
        assert c>0
        # Keep logarithms because harmonic weights can be below float range.
        log_cw = log(c)-7*pi/(2*b)
        log_gain = min(log_cw,log(theta/40))
        log_delta = min(log(theta/1000),log_cw-log(5),log_gain+log(3*(L-1)/100))
        assert log_delta+log(A/L) < log(2*c)
        assert log_gain+log(3*(L-1)) > log(28)+log_delta
        assert log(4*theta/100) >= log(2)+log_delta
    for h in [20,100,1000]:
        for r in [3*h,10*h,100*h]:
            assert (h-1)*(2*r-h-1) >= max(h*r, F(441,100)*h*h)
            assert r*sqrt(1-1/(4*h*h))-1.5-r/8 >= .8*r
    print("Root boundaries, tilt distances and three strictly positive deficit choices pass.")


def primitive(poly, x):
    return sum(v*x**(k+1)/(k+1) for k,v in enumerate(poly))


def wedge():
    # At fixed transverse coordinates use B=s u², div C=s², P=-u³/3-u s²,
    # so ∂u P = -∂s B - div C. Integrate from u=-s, preserving orientation.
    for u0 in map(F,[-4,0,4]):
        lo,hi=F(10),F(37)
        def int_s(p):
            return primitive(p,hi)-primitive(p,lo)
        def end(s):
            return s*(u0**3+s**3)/3
        lhs=int_s([-u0**3/3,0,-u0])
        zero=int_s([0,0,0,F(7,3)])
        div=int_s([0,0,u0,1])
        assert lhs == zero-(end(hi)-end(lo))-div
        # Changing the moving-endpoint sign breaks this identity.
        assert lhs != zero-2*int_s([0,0,0,1])-(end(hi)-end(lo))-div
    for t,x,y,u in product(map(F,[-7,0,5]),repeat=4):
        def K(t,u):
            a=t-u
            return [2*(a-x)*z-(a*a-x*x-y*y)*n
                    for z,n in zip([a,x,y],[1,1,0])]
        assert K(u+x,u)==[y*y,y*y,0]
        assert [a+b-2*c for a,b,c in zip(K(t,u),K(t,-u),K(t,0))]==[2*u*u,-2*u*u,0]
    print("Oriented wedge fluxes and conformal second differences pass exactly.")


def pair_excess():
    for j in range(1,6):
        h=10**5
        p=1/sqrt(h)
        q=-2/sqrt(h)
        E=sqrt(1+p*p)
        Ep=sqrt(1+q*q)
        z=(p-q)**2-(E-Ep)**2
        assert isclose(z,(E+Ep)**2-(p+q)**2-4,abs_tol=2e-15)
        assert isclose((h*z)**j,9**j,rel_tol=2e-5)
    for lam,k in product([F(1,3),F(5,2),F(12)],repeat=2):
        E=(1+lam*lam+k*k)/(2*lam)
        assert (E-lam)**2+k*k+1==E*E
        assert 1/lam<=2*E
    print("Threshold excess and light-front shell identities pass.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    polarizations()
    barrier()
    wedge()
    pair_excess()
