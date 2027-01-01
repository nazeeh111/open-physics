"""Finite-cluster consequences of the contact certificate.

This endpoint check assumes the radial calculation from tilt.py and recomputes
the final inequalities from the profiles and recorded rational integral.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from envelope import read, spread
from lower import K,C,pi_lower
from tilt import constants,endpoint

def root(x):
    scale=10**14
    return F(1+isqrt(x.numerator*scale**2//x.denominator),scale)

def proof():
    d,h,H,q,a,s,U,alpha,k,t,J,lam=constants()
    n,V=read(Path(__file__).with_name('shell.json'))
    ca,cb,cc,ce=[spread(n,row) for row in V]
    raw=F(537985172324736771,4096000000000000000)
    assert endpoint((ca,cb,cc,ce),raw,False)>0
    T=[4*K*(t-k)+3*lam*cc,6*lam*cb,6*lam*ce]
    L=sum(T[i]*T[j]/(i+j+3) for i in range(3) for j in range(3))
    R=sum(T[i]/(i+q+3) for i in range(3))
    assert R/s+F(1,2*q+3)<alpha*U
    Z=sum(T)+root(2+J*max(a,h-a)**2)
    b0=(L+s*R)/U+alpha*J*(h-a)**2+lam*raw
    b1=(U/2+19*Z*Z/(54*U)+root(F(2,27))*Z+q*a/3+
        16*K*k*root(F(6))/3+lam*(6*ca+3*cc+3*ce))
    b2=2+q*a+6*lam*(cb+cc+ce)
    b3=2+lam*(6*ca+3*cc/2)
    b4=h*(root(F(6))+2)*C
    assert b1>b2
    r=b3*b3/(2*(b1-b2))
    slope=b1+b4+r
    assert slope>0
    delta=(h-b0-r)/slope
    penalty=h/slope
    # h <= b0 + r + slope*D + h P(union)/(3V).
    # Relax the two coefficients separately before returning to unit cells.
    diff=F(51567,10**7)
    charge=F(10708,10**6)
    assert delta>=diff and penalty<=charge
    scale=10**10
    print('relative gain x10^10 down',delta*scale//1,
          'exterior fraction x10^10 up',-(-penalty*scale//1))
    pi=pi_lower()
    base=F(48609,10000)
    assert 36*pi*(1+diff)**3>base**3
    print('full density at least (1 +',diff,') times ball area, greater than',base)
    # Compare to the easier upper bound 5.288339 for the explicit construction.
    c=F(48359758,10**7)
    target=F(5288339,10**6)
    assert c**3<36*pi
    assert c*(1+diff)>base
    vol=((1-charge)*c/(target-c*(1+diff)))**3
    assert 1402<vol<1403
    print('exterior charge',charge,'minimum volume x10^3 down',vol*1000//1)
    print('excludes at most 1402 capped chambers in an isolated finite cluster at',target)
    return diff,charge,vol

if __name__=='__main__':
    if not __debug__:raise ValueError('Enable assertions')
    proof()
