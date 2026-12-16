"""Finite arithmetic checks of the three-axis fan and slice determinant counts."""
from collections import Counter
from itertools import product


def fan():
    tests=0
    for k in range(1,9):
        v=2**k
        for u in (2**j for j in range(k)):
            count=Counter()
            for h,t in product(range(v),range(u,2*u)):
                a,b=u*h//v,2*u*h//v
                path=[(i,a,0) for i in range(u,t)]+[(t,j,1) for j in range(a,b)]+[(i,b,0) for i in range(t,2*u)]
                assert len(path)<=2*u and len(set(path))==len(path)
                count.update(path)
            assert max(count.values())<=v
            assert sum(z*z for z in count.values())<=2*(v*u)**2
            tests+=1
    return tests


def chain():
    count=0
    for k in range(0,100):
        for h in range(k+1):
            for j,last in ((1,0),(2,1),(2,2)):
                m=k+h
                # Inverse scale powers are compared with B≤s^{-1}.
                trace=max(m+j-4,0)
                if m>=2:
                    assert trace<=m-2
                if m==1 and last:
                    assert trace==0
                col=max(m+j-2,0)
                assert col<=m
                row=m+j-int(last>0)
                assert row<=m+1
                count+=1
    return count


if __name__=="__main__":
    print("fan stage current bounds",fan())
    print("chain trace, row and column powers",chain())
