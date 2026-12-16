"""Counting bounds and threshold exponent in dyadic gauge interpolation."""
from fractions import Fraction as F
from itertools import product


def main():
    geom=optimal=fails=heights=0
    for p in (2,3,4,6,8):
        for bits in product((0,1),repeat=7):
            recip=[F(z,2**i) for i,z in enumerate(bits)]
            assert sum(recip)**p<=2**p*sum(a**p for a in recip)
            geom+=1
        for weights in product((1,2,4),repeat=3):
            # b_i = c_i^(p+1) makes the optimal thresholds rational.
            b=[F(x)**(p+1) for x in weights]
            denom=sum(F(x)**p for x in weights)
            eta=[F(x)**p/denom for x in weights]
            cost=sum((x/y)**p for x,y in zip(b,eta))
            assert cost==denom**(p+1)
            assert sum(b)**p<=cost
            competitor=sum((x*sum(b)/x)**p for x in b)
            assert competitor>=cost
            fails+=competitor>cost
            optimal+=1
    for p in (2,3,4):
        for j in range(1,40):
            U=2**j
            val=F(0)
            for i in range(j+1):
                r=2**i
                a=F(1,r**(p+1))+F(1,r*U**(p-1))
                assert r*a>=F(1,U**(p-1))
                val+=a*r**p
                heights+=1
            assert val<=4
    print(geom,'scale lists,',optimal,'threshold identities,',fails,'strict competitors,',heights,'height bounds')


if __name__=='__main__':
    main()
