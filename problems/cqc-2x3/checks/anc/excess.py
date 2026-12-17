#!/usr/bin/env python3
"""Exact interval proof of a bound on CQC excess when Alice is a qubit.

Run python3 excess.py from any directory. Only Python integers and Fractions
enter the verifier. Optional --generate uses Decimal to propose tangents and
the same rational tests to decide which intervals to keep.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

UNIT = 10**38
N = 43
DATA = Path(__file__).with_name('tangents.txt')
LOW = Q('0.0233623406931')
HIGH = Q('0.0233623406932')

def check(cond, what):
    if not cond:
        raise ValueError(what)

@lru_cache(maxsize=None)
def reduced(y):
    """Enclose log(y) in [1,2] by summing floor-rounded atanh terms."""
    check(1 <= y <= 2, 'range reduction')
    v = (y-1)/(y+1)
    a, b = v.numerator, v.denominator
    s = sum((2*UNIT*a**k)//(k*b**k) for k in range(1, 2*N, 2))
    return Q(s,UNIT), Q(s+N+1,UNIT)

LOG2 = reduced(Q(2))

@lru_cache(maxsize=None)
def log_bounds(x):
    check(x > 0, 'log domain')
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Q(2)**k
    if y < 1:
        k -= 1
        y *= 2
    a,b = reduced(y)
    return a+k*LOG2[int(k<0)], b+k*LOG2[int(k>=0)]

def atanh(t):
    check(0 <= t < 1, 'atanh domain')
    a,b = log_bounds((1+t)/(1-t))
    return a/2,b/2

def roots(t):
    check(0 < t < 1, 'square root domain')
    a = isqrt(t.numerator*UNIT**2//t.denominator)
    return Q(a,UNIT), Q(a+1,UNIT)

def H_low(t):
    a,_ = roots(t)
    check(a > 0, 'radius precision')
    return atanh(a)[0]/a

def g(t):
    """Enclose g(sqrt(t)) for 0 < t < 1."""
    a,b = roots(t)
    la,lb = log_bounds(1-t)
    return la/2+a*atanh(a)[0], lb/2+b*atanh(b)[1]

@lru_cache(maxsize=None)
def center(s):
    a,b = g(s*s/2)
    c,d = g(s*s/4)
    return a-2*d,b-2*c

def line(x,z):
    """A supporting plane, restricted to the symmetric line, rounded down."""
    t=x*x+z*z
    check(0 < z <= x and t < 1, 'tangent domain')
    h=H_low(t)
    ax,az=atanh(x),atanh(z)
    D=(ax[1]-az[0])/(x-z) if z<x else 1/(1-x*x)
    check(h>=D,'not a supporting point')
    c=log_bounds((1-t)/((1-x*x)*(1-z*z)))[0]/2
    m=((x+z)*h-ax[1]-az[1])/2
    return c,m

def validate(a,b,x,z):
    check(1 <= a < b <= Q(4,3),'bad interval')
    c,m=line(x,z)
    return max(center(p)[1]-c-p*m for p in (a,b))/LOG2[0]

def witness():
    # Mixed conditional qubits. The two Bob labels are even/odd in both bases.
    x,z=Q('0.99440008'),Q('0.04285957')
    t=x*x+z*z
    check(0 < t < 1,'conditional state positivity')
    # In the Fourier transform the pair j,j+2 acquires a relative (-1)^k.
    check([[abs(1+sign*(-1)**k)**2 for k in range(4)] for sign in (1,-1)]
          == [[4,0,4,0],[0,4,0,4]], 'record supports')
    low=center(x+z)[0]-g(t)[1]+g(x*x)[0]+g(z*z)[0]
    check(low > LOW*LOG2[1],'lower witness')
    return low/LOG2[1]

def verify(rows):
    check(2*UNIT*9 < 8*(2*N+1)*3**(2*N+1),'logarithm tail')
    check(center(Q(1))[1] < HIGH*LOG2[0],'initial interval')
    check(H_low(Q(8,9)) > Q(9,5),'terminal interval')
    end=Q(1)
    worst=Q(0)
    for a,b,x,z in rows:
        check(a == end, 'gap or overlap in partition')
        upper=validate(a,b,x,z)
        check(upper < HIGH,'insufficient upper bound')
        worst=max(worst,upper)
        end=b
    check(end==Q(4,3),'incomplete partition')
    lower=witness()
    print(f'{len(rows)} tangent intervals cover [1,4/3]. Both outer intervals pass.')
    print('Largest interior upper bound in units of 10^-16 bits, rounded up:',
          -((-worst*10**16)//1))
    print('Dimension-four excess in units of 10^-16 bits, rounded down:',
          (lower*10**16)//1)
    print('0.0233623406931 < maximum excess in bits < 0.0233623406932')

def propose(s):
    from decimal import Decimal as D, localcontext
    with localcontext() as ctx:
        ctx.prec=58
        S=D(s.numerator)/D(s.denominator)
        def A(t):
            return ((1+t)/(1-t)).ln()/2
        def slope(d):
            x,z=(S+d)/2,(S-d)/2
            r=(x*x+z*z).sqrt()
            return A(r)/r-((A(x)-A(z))/d if d else 1/(1-x*x))
        if slope(D(0))>=0:
            return s/2,s/2
        lo,hi=D(0),(2-S*S).sqrt()
        for _ in range(85):
            d=(lo+hi)/2
            if slope(d)<0:
                lo=d
            else:
                hi=d
        d=Q(int(hi*10**19)+1,10**19)
        return (s+d)/2,(s-d)/2

def generate(a,b,dep=0):
    check(dep<=30,'tangent search stopped')
    s=(a+b)/2
    x,z=propose(s)
    if validate(a,b,x,z)<HIGH:
        yield a,b,x,z
    else:
        yield from generate(a,s,dep+1)
        yield from generate(s,b,dep+1)

def read_rows():
    return [tuple(map(Q,row.split())) for row in DATA.read_text().splitlines()]

if __name__=='__main__':
    if sys.argv[1:]==['--generate']:
        rows=list(generate(Q(1),Q(4,3)))
        verify(rows)
        print('Writing',DATA)
        DATA.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows))
    elif sys.argv[1:]:
        raise SystemExit('expected no arguments or --generate')
    verify(read_rows())
