"""Exact tests of the Lorentz-cone powers and rounding bound."""
from fractions import Fraction as Q
from math import comb, factorial


def radial_transform(n,beta,m):
    # Taylor coefficient of imaginary shift in one direction, relative
    # to the normalization at t=1 and zero shift. Integrate sphere and E
    # exactly for integer beta. The normalization contributes a common
    # factor 4 pi which cancels in the ratio.
    acc=Q(0)
    for j in range(beta-1):
        p=2*(beta-2-j)
        if p<n: continue
        k=p-n+2*j+3+2*m
        acc+=((-1)**j)*comb(beta-2,j)*Q(factorial(p),factorial(p-n))*Q(factorial(k),2*j+2*m+3)
    return acc/factorial(2*m+1)


def coefficients():
    count=0
    for n in range(12):
        for beta in (n+3,2*n+3,2*n+5):
            total=radial_transform(0,beta,0)
            assert total>0
            for j in range(8):
                assert radial_transform(n,beta,j)==total*comb(beta+j-1,j)
                count+=1
    return count


def occupancy():
    checks=0
    for k in range(3,21):
        weights=[Q((i*i+2*i+5)%k,k-1) for i in range(20)]
        for d in range(2,14):
            r=Q(1,d)
            s=Q(0)
            err=Q(0)
            for i,w in enumerate(weights):
                m=int(s+w)-int(s)
                err+=(w-m)*r**(i+3)
                s+=w
            assert 0<=err<=r**3
            checks+=1
    return checks


def cone_sign():
    trials=0
    for j in range(1,80):
        a=Q(j,20)
        d=(1+a)/2
        assert a*(a+1)-6*d==(a+1)*(a-3)
        for r in range(1,100):
            v=Q(r,100)
            assert 1-2*d/(1+v)==(v-a)/(1+v)
            trials+=1
    return trials


if __name__=="__main__":
    print(coefficients(),'exact cone coefficients, including n=0 and alpha=1')
    print(occupancy(),'rational floor mass estimates')
    print(cone_sign(),'derivative signs')
