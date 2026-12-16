"""Dyadic witness, polar and high-moment exponent checks."""
from fractions import Fraction as F


def main():
    counts = dict(tails=0, bounds=0, dimensions=0, fan=0, horizons=0, missed_type=0)
    for p in (2,3,4):
        for exponent in range(1,22):
            M=1<<exponent
            for u in range(1,14):
                U=1<<u
                cost = 0
                for j in range(1,u+1):
                    r=1<<j
                    threshold=F(M,r**(p+1))+F(M,r*U**(p-1))
                    chosen=(threshold.numerator+threshold.denominator-1)//threshold.denominator
                    assert chosen*r*U**(p-1)>=M
                    assert chosen*r**(p+1)>=M
                    cost+=(chosen-1)*r**p
                    counts["tails"]+=1
                assert cost <= 3*M
                counts["bounds"]+=1
    for b in range(8,513):
        n,q=b//4,b//2
        assert 3*b <= 4*b-4*n
        assert 2*(n+4*b+2*n) <= 11*b
        assert 2*(n+b)+7*b+2*n <= 10*b
        assert 2*(n+b)+9*b+2*n <= 12*b
        # Rate after at most 2^(2n) selections.
        assert 6*b+4*n <= 7*b
        assert 2*(b+n)+4*n <= 7*b
        assert 2*(2*b)+4*n <= 7*b
        for u in range(0,q+1):
            assert -5*u-2*(2*b-3*u) == u-4*b
            assert -5*u-(2*b-3*u) == -2*(b+u)
            assert -4*u <= -u
            counts["fan"]+=1
        counts["horizons"]+=1
        counts["missed_type"] += 6*b+6*n>7*b
    for dim in range(1,40):
        for p in (6,8):
            assert 3*p<2*((dim+12)-dim+1)
            counts["dimensions"]+=1
    assert counts["missed_type"]>0
    print(counts)


if __name__=="__main__":
    main()
