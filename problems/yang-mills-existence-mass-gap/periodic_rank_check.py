"""Exact rational tests for the positive-shift periodic transfer comparison."""
from fractions import Fraction as Q
from itertools import product


def power(i, j, lam, n):
    # Kernel of lambda I+(1-lambda)J on two sites with counting measure.
    return (1 + ((-1)**(i+j))*lam**n)/2


def trace(lam,n):
    return 1+lam**n


def parseval(values):
    return [(values[0]+values[1])/2,(values[0]-values[1])/2]


def compare(lam,n,ell):
    Z=trace(lam,n)
    d=1-trace(lam,n+ell)/Z
    v2=1-2*trace(lam,n+ell)/Z+trace(lam,n+2*ell)/Z
    assert 0<=v2<=d
    a=b=c=Q(0)
    corr=[Q(0),Q(0)]
    via_marks=[Q(0),Q(0)]
    for path in product(range(2), repeat=ell+1):
        p=Q(1)
        for i in range(ell):
            p*=power(path[i],path[i+1],lam,1)
        left,right=path[0],path[-1]
        raw=p*power(left,right,lam,n-ell)/Z
        bridge=p*power(left,right,lam,n)/Z
        surrogate=p/2
        assert bridge<=surrogate
        a+=abs(raw-bridge); b+=surrogate-bridge; c+=abs(raw-surrogate)
        f=[Q(2*(left^u)-(path[1]^u),2) for u in (0,1)]
        g=[Q(3*(right^u)-2*(path[-2]^u),3) for u in (0,1)]
        fp,gp=parseval(f),parseval(g)
        assert sum(abs(x*y) for x,y in zip(fp,gp))<=1
        for u in (0,1):
            corr[u]+=(raw-surrogate)*f[0]*g[u]
            via_marks[u]+=(raw-surrogate)*fp[u]*gp[u]
    assert a*a<=v2 and b==d and c<=a+b
    assert parseval(corr)==via_marks
    assert sum(map(abs,via_marks))<=c


if __name__=='__main__':
    count=0
    for i in range(1,10):
        for ell in range(2,6):
            for n in (2*ell+1,2*ell+4,4*ell):
                compare(Q(i,10),n,ell)
                count+=1
    print('positive-shift HS, variation and Fourier averaging cases',count)
    for m in range(2,8):
        N=m*m
        lam=Q(1,m**(m*m))
        modes=m**(m**4-1)
        assert modes*lam**N==Q(1,m)
        assert modes*lam**(N-m)==m**(m**3-1)
    print('strict positive versus negative shift examples checked exactly')
