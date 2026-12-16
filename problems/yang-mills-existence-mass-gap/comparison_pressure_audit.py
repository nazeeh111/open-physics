"""Rational controls on padded slabs and original-period reflected rows."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def widths():
    ok=wrong=0
    for R,s,a in product(range(4,201,4),range(2,38,2),[1,3,9,45,105]):
        n=2*(R//(2*s))
        if n<2:
            continue
        w=Q(2*(R*a//(2*n)),a)
        assert s<=w and Q(n*(R-w),n-1)>=R
        assert 0<=R-n*w< Q(2*n,a)
        b=Q(1,w*n)-Q(1,R)
        assert 0<=b<2*Q(n,a*R)/(w*n)
        if n*s<R:
            assert Q((n+2)*(R-s),n+1)<R
            wrong+=1
        ok+=1
    return ok,wrong


def rows():
    # F is an arbitrary integer kernel, T has eigenvalues 3 and 0.
    # a_2k=Tr (F^*F)^k T^(R-2ks). Multiplication works at exact
    # divisibility as well as in the presence of residual and singular T.
    ok=noncommute=closing=0
    for l,m,n,h in product(range(-2,3),repeat=4):
        A=(l*l+n*n,l*m+n*h,m*m+h*h)
        def mul(x,y):
            p,q,r,s=x
            a,b,c=y
            return (p*a+q*b,p*b+q*c,r*a+s*b,r*b+s*c)
        powers=[(1,0,0,1)]
        for _ in range(7):
            powers.append(mul(powers[-1],A))
        for R,s in product(range(4,16),range(1,6)):
            M=R//(2*s)
            if M==0:
                continue
            row=[p[0]*3**(R-2*s*k)+p[3]*int(R==2*s*k)
                 for k,p in enumerate(powers[:M+1])]
            marked=l*3**(R-s)
            assert marked**2<=row[0]*row[1]
            assert all(b*b<=a*c for a,b,c in zip(row,row[1:],row[2:]))
            assert marked**(2*M)<=row[0]**(2*M-1)*row[-1]
            assert row[-1]<=3**(R-2*M*s)*(A[0]+A[2])**M
            if A[1]:
                noncommute+=1
            if R==2*M*s:
                closing+=1
            ok+=1
    return ok,noncommute,closing


def costs():
    ok=0
    for R in range(32,160,4):
        for lengths in ((4,6,8,12),(2,4,6,8),(6,8,10,16)):
            count=[2*(R//(2*s)) for s in lengths]
            cap=Q(R**4,prod(count))
            for i in range(4):
                B=prod(2*s for s in lengths[:i])*R**(3-i)
                n=count[i]
                s=lengths[i]
                weight=Q(n*s*B,prod(count))*Q(prod(count[:i]),2**i)
                assert weight==prod(lengths[:i+1])*Q(R**(3-i),prod(count[i+1:]))
                assert prod(lengths)<=weight<=cap
                ok+=1
    return ok


if __name__=="__main__":
    print("Widths and adverse ceilings",widths())
    print("Original periods, noncommuting, exact closures",rows())
    print("Residual pressure weights",costs())
