#!/usr/bin/env python3
"""Independent finite controls for the cutoff-comparison review."""
from fractions import Fraction as F
from math import exp, hypot, sqrt


def symmetric_heat(a, b, d, t):
    # Symmetric two by two matrix on a vacuum complement.
    center=(a+d)/2
    spread=hypot((a-d)/2,b)
    lo=exp(-t*(center-spread))
    hi=exp(-t*(center+spread))
    s=(hi-lo)/(2*spread)
    return (lo+hi)/2+s*(a-center),s*b,(lo+hi)/2+s*(d-center)


def opnorm(a,b,d):
    return abs((a+d)/2)+hypot((a-d)/2,b)


def rank_and_form():
    # H=diag(1,2) and Q onto (sqrt(3),1)/2. Both are realizable on
    # the complement of constants on three equally likely outcomes.
    # Q there is conditional expectation for the partition {1},{2,3}.
    # Keeping a mode with mean 5/4 does not imply H >= (5/4) Q.
    # Keeping it in the entire spectral region [1,infinity) does give H >= Q.
    def det(e):
        return (1-3*e/4)*(2-e/4)-3*e*e/16
    assert det(F(1))>0 and det(F(5,4))<0
    # Test noncommuting bounded increments for H+b(I-Q).
    def matrix(b):
        return 1+b/4,-sqrt(3)*b/4,2+3*b/4
    count=0
    for i in range(12):
        b=4/(i+1)
        a=4/(i+2)
        for t in (2**(-i),1/3,2.):
            left=symmetric_heat(*matrix(a),t)
            right=symmetric_heat(*matrix(b),t)
            assert opnorm(*(x-y for x,y in zip(left,right)))<=t*(b-a)+1e-13
            count+=1
    return count


def periodic():
    # Vacuum and a sign mode. The sign observable interchanges them.
    # Compare the projected color blocks at one fixed lag, using exact powers.
    q=F(1,2)
    last=F(0)
    for j in (4,8,16,32):
        p=F(j,j+1)
        L=j*j
        assert p**(L//2)<=F(1,j)
        d=2**(2*L)
        field=(p+p**(L-1))/(1+p**L)
        constant=(q*p+(q*p)**(L-1))/(1+(q*p)**L)
        actual=(q*p+(q*p)**(L-1)+(d-1)*q**L*(p+p**(L-1)))/(
                1+(q*p)**L+(d-1)*q**L*(1+p**L))
        assert constant<q and abs(actual-field)<=4*q**L
        assert actual>last
        last=actual
    assert last>F(24,25)
    return float(last),float(constant)


def budget():
    # p=2, old heat diag(1), new diag(1,1/m,...,1/m) with m^2 soft entries.
    # Moving the extra block from B to R tests both charges separately.
    for m in (3,4,8,16,32):
        w=1+m*m*F(1,m)**2
        assert w==2
        assert w==1+m*m*F(1,m)**2
        assert w<=exp(2*sqrt(m*m*(1/m)**2))
        assert w>exp(2/m)
    return 5


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("These checks need assertions.")
    print("Noncommuting heat comparisons",rank_and_form())
    print("Periodic two-point with and without color",periodic())
    print("Operator norm false substitutes",budget())

