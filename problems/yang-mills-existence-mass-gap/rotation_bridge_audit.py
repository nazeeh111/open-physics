"""Independent orientation, displacement and contour cost controls."""
from fractions import Fraction as Q
from itertools import product
from math import exp,pi,sqrt,comb,isclose
from cmath import exp as cexp


def connection():
    # Two tensor-factor flips J_i,J_j. H=3 n_i+2 n_j. J_i(t) and J_j
    # commute for all t. The tested matrix entry is <11|·|00>.
    h_i,h_j=3,2
    r=3
    for s in [-.125,-.03,0,.03,.125]:
        # First factor on the left has the earlier Euclidean time.
        # Two Wick factors (-i)^2=-1.
        Eafter=h_j if s<=0 else h_i
        A=-exp(-(r+min(0,s))*(h_i+h_j)-abs(s)*Eafter)
        x=-exp(r*(h_i+h_j))*A
        def k_minus(z):
            return cexp(1j*z*(h_i+h_j))*cexp(-1j*z*h_j)
        def k_plus(z):
            return cexp(1j*z*h_i)
        assert abs(x-k_minus(1j*s))<1e-13
        assert abs(x-k_plus(1j*s))<1e-13
        if s:
            assert abs(x-k_minus(-1j*s))>0.12
    print("Correct orientation identified by two commuting independent flips.")


def shifts():
    patterns=list(product([-1,1],repeat=4))
    for signs in patterns:
        s=Q(1,16)
        times=[0,Q(1,2)+signs[0]*s,1,Q(3,2)+signs[1]*s,
               2,Q(5,2)+signs[2]*s,3,Q(7,2)+signs[3]*s]
        for l,r in zip(times,times[1:]):
            assert (r-l)*Q(2,3)>=Q(7,24)>Q(1,4)
    assert Q(1,8)-2*(Q(1,128)+Q(1,32))>Q(1,32)
    # Four independently displaced sites in one doubled power.
    eps=Q(1,1024)
    def vals(e,q):
        out=Q(1)
        for i,sign in zip(e,[1,-1,1,-1]):
            x=sign*eps*i
            out*=((-1)**(q-i))*comb(q,i)*(1+x)**q
        return out
    fact=1
    for q in range(1,6):
        fact*=q
        v=sum(vals(e,q) for e in product(range(q+1),repeat=4))
        assert v==eps**(4*q)*fact**4
    # A common displacement of the doubled word misses those differences.
    assert ((1+eps)**2*(1-eps)**2-1)/eps!=1
    print("Projected gaps and exact independent differences of orders 1–5 pass.")


def cost():
    assert 2*sqrt(2)*exp(9)+8*exp(1)/sqrt(pi)<2**16
    for l in range(15):
        T=2**(6+1.5*l)
        R=2**(28+3*l)
        g=2.0**(-l-1)
        assert isclose(2**16*T*T,R,rel_tol=1e-14)
        assert isclose(g*g*T*T/4,256*2**l,rel_tol=1e-14)
        assert g*T*T/2>=2
        assert R/8192/T**2>=8-1e-12
    assert 2**119*4097*2**12<64*2**144
    print("Exterior and recursive constants pass.")


connection()
shifts()
cost()
