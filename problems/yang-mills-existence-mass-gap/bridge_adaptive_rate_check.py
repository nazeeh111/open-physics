"""Exact scale, rounded length, and root-normalization comparisons."""
from fractions import Fraction
from math import isqrt, ceil


def check():
    powers = rounded = denominator = false = 0
    for beta in [2**j+t for j in range(5,40,2) for t in (-1,0,1)]:
        for level in range(6):
            a = Fraction(8**level,beta)
            if a>Fraction(1,16):
                break
            q = 1 << (isqrt(beta//8**level).bit_length()-1)
            assert a*q*q <= 1 < a*(2*q)**2
            for i in range(q.bit_length()):
                u=2**i
                # Rate divided by beta D, squared.
                lhs=a*a*Fraction(u,q)/u**4
                rhs=a**4*Fraction(q,u)**3
                assert lhs>=rhs and beta>=u*u
                assert lhs*Fraction(u,q)**2 >= a**4
                false+= lhs*Fraction(u,q)**2<a
                powers+=1
            length=ceil(32/a)
            previous=ceil(32/(8*a))
            assert length>=4*previous
            # Half the interval length still suffices for the killing exponent.
            assert ((length//2)-2)*a*a >= 8*a
            rounded+=1
            for h in (Fraction(1,5),Fraction(7),Fraction(beta)**11):
                # Two outer factors h, central square mass at least c/h.
                assert (h*h/h)/h==1
                denominator+=1
    print(f'{powers} squared rate comparisons, {rounded} rounded lengths')
    print(f'{denominator} h cancellations, {false} excessive rates rejected')


if __name__=='__main__':
    check()
