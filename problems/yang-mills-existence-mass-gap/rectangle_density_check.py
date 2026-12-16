"""Exact algebraic controls for compact rotations, densities and high moments.

The Bessel checks are conditional one-link examples on the circle group.
They bound entire positive series using a certified geometric remainder.
No physical mass is sampled.
"""
from fractions import Fraction as Q
from math import factorial,isqrt
from itertools import product


def bessel(beta,m):
    x=Q(beta,2)
    term=x**m/factorial(m)
    value=term
    for j in range(1,49):
        term*=x*x/(j*(m+j))
        value+=term
    ratio=x*x/(49*(m+49))
    assert 0<ratio<1
    return value,value+term*ratio/(1-ratio)


def rot(stats):
    for beta in (1,2,4,8,16):
        lo0,hi0=bessel(beta,0)
        for k in range(1,13):
            lo,hi=bessel(beta,k)
            low,high=lo/hi0,hi/lo0
            assert 0<low<=high<1
            assert high**2*(beta+k*k)<=beta
            stats["score"]+=1
            for S in (1,2,3,6,10,16):
                assert high**(2*S)*(beta+k*k)**S<=beta**S
                y=min(Q(1),Q(S*k*k,beta))
                assert y/4<=1-high**S<=1-low**S<=2*y
                stats["product"]+=1
                stats["missing_casimir"]+=1-high**S>2*Q(S,beta)


def profiles(stats):
    for side in range(256,12289):
        R=1<<((isqrt(side)//16).bit_length()-1)
        assert 256*R*R<=side<1024*R*R
        for S in (side,side+1,5*side):
            assert side*(R*R+S)<=1025*S*R*R
            assert S+12*R<=2*S
            stats["profiles"]+=1
    for S in (1,2,5,8,13):
        for i in range(1,S+1):
            assert Q(i,S)-Q(i-1,S)==Q(1,S)
            stats["increments"]+=1
    # Product Gaussian neighborhoods. Moving independently in each favorable
    # component costs at most the sum of their squared radii.
    for a,b,c in product(range(1,12),repeat=3):
        x,y=Q(a,c),Q(b,c)
        assert x*x/2-(x-y)**2<=y*y
        stats["ball"]+=1
    # Loss of the variance term in a two-density logarithmic derivative.
    for r in range(1,9):
        a=Q(r,9)
        for x,y in product(range(-3,4),repeat=2):
            z=a*x*x+(1-a)*y*y-(a*x+(1-a)*y)**2
            assert z==a*(1-a)*(x-y)**2 and z>=0
            stats["strict_mixture"]+=z>0


def main():
    stats=dict(score=0,product=0,missing_casimir=0,profiles=0,increments=0,ball=0,strict_mixture=0)
    rot(stats)
    profiles(stats)
    assert stats["missing_casimir"]>0
    print(stats)


if __name__=="__main__":
    main()
