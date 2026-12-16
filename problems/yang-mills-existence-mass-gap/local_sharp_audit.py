"""Finite checks of the compression and free-field lower estimates."""
from collections import Counter
from fractions import Fraction as F
from math import pi,sqrt


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def ball(x,r):
    return sum(a*a for a in x)<=r*r


def discrete(n):
    # Discrete single-particle surrogate only. Zero momentum is assigned
    # homogeneous test weight one here, not continuum density |p|^-1.
    origin=(0,0,0)
    draws=[origin]+[tuple(s*int(i==j) for i in range(3))
                    for j in range(3) for s in (-1,1)]
    q=len(draws)
    mass=Counter({origin:1})
    for l in range(1,n+1):
        zprev=sum(v for k,v in mass.items() if ball(k,2))
        inner=sum(v for k,v in mass.items() if ball(k,1))
        assert 8*inner >= zprev
        new=Counter()
        pairs=0
        for k,v in mass.items():
            for d in draws:
                h=plus(k,d)
                new[h]+=v
                if ball(k,2) and ball(h,2):
                    pairs+=v
        z=sum(v for k,v in new.items() if ball(k,2))
        assert z <= q*zprev
        assert pairs >= q*inner
        # With g normalized indicator and q_low=g, compute the squared
        # overlap divided by the particle number using ordered tuples.
        assert F(pairs*pairs,q*z*zprev) >= F(1,64)
        mass=new


def gradient():
    # Exact use of pi>3.14 for the strict printed constant.
    assert F(7680)/F(314,100) < 50**2
    # Endpoint dimension d=2. Mean energy times L^1/2 is 2 pi.
    # Take q exactly r^-1/2 on the chosen annulus for this integral.
    for j in range(1,21):
        L=16**j
        energy=2*pi/sqrt(L)
        mean=4*pi*L**.25
        assert abs(energy*mean*mean-32*pi**3) < 1e-10
    # Narrow-support contradiction exponents.
    for d in range(3,10):
        for i in range(1,9):
            beta=F(2)-F(1,2**i)
            assert F(d-2,2)<(F(d)-beta)/2
            assert F(3*(d-2),2)>F(d-2,2)


if __name__=="__main__":
    discrete(8)
    print("8 discrete three-dimensional overlap tests passed")
    gradient()
    print("52 bound, 20 annulus and 56 narrowing-power checks passed")
