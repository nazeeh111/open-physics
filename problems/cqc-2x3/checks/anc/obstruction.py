#!/usr/bin/env python3
"""Rational sign checks for a rank-four state and its two crossed bounds."""
from fractions import Fraction as Q

N = 12

def require(p):
    if not p:
        raise ValueError('sign or domain check failed')

def g(t):
    """Bounds for log 2 minus h(sqrt(t))."""
    require(isinstance(t,(int,Q)) and 0 <= t < 1)
    t=Q(t)
    s=sum(t**k/(2*k*(2*k-1)) for k in range(1,N+1))
    return s,s+t**(N+1)/(2*(N+1)*(2*N+1)*(1-t))

def combine(terms):
    return tuple(sum(c*pair[b^(c<0)] for c,pair in terms) for b in range(2))

def F(x,z):
    return combine([(1,g(x*x+z*z)),(-1,g(x*x)),(-1,g(z*z))])

def verify():
    a=Q(1,5)
    require(4*a < 1)
    half=Q(1,2)
    L=combine([(half,F(2*a,2*a/3)),(half,F(0,4*a/3)),(-1,F(a,a))])
    # lambda±=(4 ± sqrt(80/9))a². Average their powers by a recurrence.
    top=7*a*a
    require(Q(80,9)<9 and top<1)
    power=[Q(1),4*a*a]
    for k in range(2,N+2):
        power.append(8*a*a*power[-1]-(16-Q(80,9))*a**4*power[-2])
    s=sum(power[k]/(2*k*(2*k-1)) for k in range(1,N+1))
    tail=power[N+1]/((2*N+2)*(2*N+1)*(1-top))
    D=combine([(1,(s,s+tail)),(-1,g(2*a*a)),(-1,g(4*a*a)),(2,g(a*a))])
    # Rotated split at the radial qubit axis. The two Bob contrasts in
    # the rotated frame are orthogonal, with lengths a*sqrt(2/3), a*sqrt(4/3).
    # The radial qubit mean is sqrt(2)*a. Its squared conditional means
    # (sqrt(2) ± sqrt(2/3))² a² have average 8a²/3 and product 16a⁴/9.
    m=Q(8,3)*a*a
    power=[Q(1),m]
    for k in range(2,N+2):
        power.append(2*m*power[-1]-Q(16,9)*a**4*power[-2])
    require(5*a*a < 1 and Q(16,3)<(5-Q(8,3))**2)
    s=sum(power[k]/(2*k*(2*k-1)) for k in range(1,N+1))
    tail=power[N+1]/((2*N+2)*(2*N+1)*(1-5*a*a))
    R=combine([(1,(s,s+tail)),(1,g(Q(10,3)*a*a)),(-2,g(2*a*a)),
               (-1,g(4*a*a)),(2,g(a*a))])
    require(Q('-0.00001429')<L[0]<=L[1]<Q('-0.00001428'))
    require(Q('0.0011856')<D[0]<=D[1]<Q('0.0011857'))
    require(Q('0.0002592')<R[0]<=R[1]<Q('0.0002593'))
    print('Both original bounds are negative. The rotated bound and actual gap are positive.')
    for name,bounds in [('crossed',L),('rotated',R),('actual',D)]:
        print(name, 'outward-rounded in units of 10^-10 nats:',
              bounds[0]*10**10//1, -((-bounds[1])*10**10//1))

if __name__=='__main__':
    verify()
