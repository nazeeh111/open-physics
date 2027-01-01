"""Rational checks of the strict level gap in higher.tex at selected caps."""
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError('uncertified bound')


def pair(a,b,r,z):
    return (z+a*a+b*b)**2-4*a*a*r


def A(r,z):
    return pair(Q(1,16),Q(1,2),r,z)


def B(r,z):
    return pair(Q(1,8),Q(2),r,z)


def P(r,z):
    return A(r,z)*B(r,z)


def bracket(f,l,h,target):
    check(f(l)<=target<=f(h))
    for _ in range(340):
        mid = (l+h)/2
        if f(mid)<target:
            l=mid
        else:
            h=mid
    check(f(l)<=target<=f(h))
    return l,h


def compare(V):
    one=Q(1)
    p=P(one,one)
    d=min(one,V**2)
    # At the lowest full squared level, A is largest at the left
    # edge of the interval on which that level can be attained.
    if P(0,d)>=p:
        _,z=bracket(lambda z:P(0,z),Q(0),d,p)
        upper=A(0,z)/A(one,one)
    else:
        _,r=bracket(lambda r:P(r,r+d),Q(0),one,p)
        upper=A(r,r+d)/A(one,one)
    # A two-point competitor. Round the left height down so the
    # full product still reaches its maximum at the right point.
    right=one+d/2
    target=P(one,right)
    left=one-d/2
    z,_=bracket(lambda z:P(left,z),left,right,target)
    check(0<=z-left<=V**2 and P(left,z)<=target)
    lower=B(left,z)/B(one,right)
    # Report a strict lower bound for the gap, scaled by d squared.
    gap=(lower-upper)/d**2
    check(gap>0)
    return (10**9*gap.numerator-1)//gap.denominator


if __name__=='__main__':
    results=[compare(V) for V in (Q(1,2**64),Q(1,10**6),Q(1,4),Q(1,2),
                                  Q(3,4),Q(1),Q(2),Q(2**64))]
    check(min(results)>0)
    print('Certified eight two-point strict gaps')
    print('Lower bounds for 10^9 times the squared-cost gap / min(1,V^4)')
    print(results)
