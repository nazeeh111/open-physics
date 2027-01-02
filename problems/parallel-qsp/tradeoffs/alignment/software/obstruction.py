"""Rational checks for a finite obstruction to exact first-range equality."""
from fractions import Fraction as Q
from math import factorial


def require(ok):
    if not ok:
        raise ArithmeticError("inequality failed")


def exp_lower(t,order=14):
    return sum(t**j/factorial(j) for j in range(order+1))


def run(q,c,W,x):
    N=2*q-1
    m=q-1
    near=c/W**(N-2)
    far=c*W**2
    R=c**N
    v=1-1/R
    require(W>1 and far>c>near>1)
    require(near**2*far**(N-2)==R)
    require(R<exp_lower(Q(8,5)) and R<1+q)
    require(m*(c-1)>v)
    require((N-2)*(far-1)<2*(1+near))
    require(2*(1+1/near)>R-1)
    require(0<x<1)
    require((1-v*x)*(1+(far-1)*x)**m > W**(2*m+1))
    # At j=1 the pure packet contributes R/(near far^(m-1)).
    # The cost is exactly the proposed first-range baseline times W.
    require(R/(near*far**(m-1))==c**q*W)
    print(q,c,W,x,'verified')


if __name__=='__main__':
    run(100,Q(100807,100000),1+Q(1,10**9),Q(1,500))
