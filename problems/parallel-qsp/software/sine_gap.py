#!/usr/bin/env python3
"""Exact arithmetic behind the separation for the squared sine filter."""
from fractions import Fraction as Q
from math import comb, factorial, ceil
from pathlib import Path

from verify import check, read, require

FREQUENCIES = (4,6,7,9)


def sine15():
    """Recover the nonnegative target as the square of an odd Taylor sum."""
    a = [Q(0) if not k%2 else Q((-1)**(k//2)*4**k,factorial(k)) for k in range(16)]
    return [sum(a[j]*a[d-j] for j in range(16) if 0<=d-j<=15) for d in range(31)]


def contrast(p):
    # Coefficients of nonnegative Laurent powers after x=(z+z^-1)/2.
    def coefficient(j):
        return sum(p[2*i]*Q(comb(2*i,i-j),4**i) for i in range(j,16))
    return sum(p)-8*sum(coefficient(j) for j in FREQUENCIES)


def midpoint(x, y):
    """B(x/y) as a numerator and denominator, with B = sum T_2j / x^2."""
    a,b=x*x,y*y
    t=2*a-b
    s=4*a-3*b
    # T_(2j+1)/x by the two-step recurrence, denominator b^j.
    old,cur = 1,s
    for _ in range(2,7):
        old,cur = cur,2*t*cur-b*b*old
    return 4*cur*s*t,b**8


def integrate(N=32768):
    """Rational midpoint rule before multiplication by 4/pi.

    The proof uses a variation bound for the integrand, including its
    finitely many jumps.  Each sampled ordinate is rounded down.
    """
    unit=1<<24
    signed=absolute=0
    d=2*N
    for j in range(N):
        a=2*j+1
        x,y=2*a*d,d*d+a*a
        q=min(64,y//x)
        num,den=midpoint(x,y)
        signed += (num*d*d*unit)//(q*den*y)
        absolute += (abs(num)*d*d*unit)//(q*den*y)
    error=Q(18*2*156,2*N)+Q(1,unit)
    s,t=Q(signed,N*unit),Q(absolute,N*unit)
    require(s>error,"sign of the constant response")
    # 4/pi < 40/31 by pi>3.1.
    return Q(40,31)*(s+error), Q(40,31)*(t+error)


def evidence():
    S={s*i for i in FREQUENCIES for s in (-1,1)}
    require(min(FREQUENCIES)==4 and all(i+j not in S for i in S for j in S),
            "sum-free support")
    for k in range(1,20):
        # Degree at most 18, independently test the trigonometric factorization.
        x=Q(k,20)
        row=[Q(1),x]
        for _ in range(2,19):
            row.append(2*x*row[-1]-row[-2])
        p,q=midpoint(k,20)
        require(x*x*Q(p,q)==sum(row[2*j] for j in FREQUENCIES),"kernel identity")
    a,b=integrate()
    require(1+8*b+max(1,8*a-1)<34,"quadrature bound")
    root=Path(__file__).resolve().parent.parent
    proof=read(root/"joins"/"sin-15-2-4.json")["core"]
    p=sine15()
    amp=check(proof,p,2)["amplitude"][1]
    from charges import depths
    require(depths(p,proof)==[7,8] and amp<Q("1.11456"),"direct response")
    require(ceil(73780*amp**2)==91653,"direct Hoeffding count")
    bias=Q(4**17,factorial(17))
    err=bias*(2+bias)
    v=contrast(p)
    require(err<Q(1,10000) and v>Q(1501,1000),"Taylor contrast")
    for scale,lower in [(100,Q(115,100)), (1000,Q(146,100))]:
        require(v-33*err-Q(34,scale)>lower,"physical contrast")
    return a,b,v


if __name__=="__main__":
    a,b,v=evidence()
    print("upper bounds for signed and absolute integrals",a,b)
    print("exact polynomial contrast",v)
