"""Rational controls for leakage across an intervening energy interval."""
from fractions import Fraction as F


def main():
    pairs=wrong=no_guard=0
    # Pairs of exact rational singular values of the normalized transfer.
    # Rotate a rank-one label projection by a rational unit vector.
    for a in range(2,24):
        for b in range(a):
            t,u=F(a,24),F(b,24)
            for m in range(1,13):
                c=F(m*m-1,m*m+1)
                s=F(2*m,m*m+1)
                assert c*c+s*s==1
                leak=abs(c*s)
                comm=abs(t-u)*leak
                assert leak==comm/(t-u)
                wrong+=leak>comm
                pairs+=1
            fixed=F(12,25)
            assert fixed*(t-u)==(t-u)*fixed
            if b==a-1:
                no_guard+=fixed>F(1,3) and fixed*(t-u)<F(1,20)
    print("exact two-level Sylvester equalities",pairs,"guard-free failures",wrong)
    print("small commutator and fixed order-one leakage",no_guard)


if __name__=="__main__":
    main()
