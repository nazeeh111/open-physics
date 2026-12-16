"""Rank, Cramer and exponent controls for nuclear-observations."""
from itertools import product,combinations
from fractions import Fraction as Q


def stars():
    tests=bad=0
    for r,k in product(range(1,5),range(1,6)):
        rows=list(product(range(r),repeat=k))
        # Tensor coefficient T(a,b_1,...,b_k) equals one iff a=b.
        # A singleton outer flattening has r disjoint nonempty fibers.
        for j in range(k):
            fibers=[{a for a in rows if a[j]==d} for d in range(r)]
            assert all(len(F)==r**(k-1) for F in fibers)
            assert all(A.isdisjoint(B) for A,B in combinations(fibers,2))
            tests+=1
        # The center flattening is the identity, of rank r^k.
        assert len(set(rows))==r**k
        if len(rows)>r*k:
            bad+=1
        tests+=1
    return tests,bad


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def volumes():
    count=bad=0
    cols=list(product(range(-2,3),repeat=2))
    for choices in combinations(cols,3):
        a,b=max(combinations(choices,2),key=lambda p:abs(det(*p)))
        if not det(a,b):
            continue
        for x in choices:
            u=Q(det(x,b),det(a,b))
            v=Q(det(a,x),det(a,b))
            assert max(abs(u),abs(v))<=1
            assert tuple(u*r+v*s for r,s in zip(a,b))==x
            count+=1
        c,d,e=choices
        if det(c,d) and abs(det(c,e))>abs(det(c,d)):
            bad+=1
    return count,bad


def constants():
    n=0
    for r in range(1,32):
        for q,k in product(range(1,r+1),range(2,8)):
            assert (1+q)+q*(1+r)**(k-1)<=(1+r)**k
            n+=1
    assert Q(33,4*2048)-Q(1,64)<=-Q(1,128)
    # Truncation height η^{-2/p} balances both errors.
    for p in range(3,120):
        assert Q(2,p)*(p-2)/2 == 1-Q(2,p)
        n+=1
    return n


if __name__=="__main__":
    print('Star tensor checks, additive rank failures',stars())
    print('Cramer checks, arbitrary basis failures',volumes())
    print('Constants',constants())
