"""Independent moment, localization and spectral checks of the cubic plan."""
from fractions import Fraction as Q
from math import exp,pi,sin


def main():
    counts=dict(orders=0, positions=0, semigroup=0, zero=0, dropped_derivative=0)
    for inv in range(101,451):
        eta=Q(1,inv)
        p=20*inv
        n=Q(1,3)-4*eta
        B=-Q(1,2)+2*eta
        b=-Q(1,2)+eta
        assert Q(3,2)*n + 2*B < b
        assert B <= n/2+b
        assert 6*n-11 <= -7
        assert Q(3*p,4)+1+2*n <= Q(3*p,4)+2+4*eta
        assert 3*(Q(p,4)+2) + (1-Q(3*p,4)) >= 7
        assert 1-Q(p,2) - 3*n >= 1-Q(3*p,4)
        assert -14-6*n + 2*eta >= 1-Q(3*p,4)
        counts["orders"]+=1
    for n in (1,4,16,64,256):
        s=1
        while s*s<=n:
            for l in range(1,s*s+1):
                assert max(s,l)<=s*s and 2*max(s,l)+2<=4*n+4
                counts["positions"]+=1
            s*=2
    c=1/32
    for H in (8,12,19,37,64):
        for k in range(H):
            lam=4*sin(pi*k/H)**2
            for r in (1,2,4,8,16,32,64,128):
                z=1-c*lam
                g=sum(lam*z**(2*t) for t in range(r))
                assert g <= 1/(2*c-12*c*c)+1e-12
                if k==0:
                    assert g==0
                    counts["zero"]+=1
                counts["dropped_derivative"]+=sum(z**(2*t) for t in range(r))>1/(2*c-12*c*c)
                counts["semigroup"]+=1
    assert counts["dropped_derivative"]>0
    print(counts)


if __name__=="__main__":
    main()
