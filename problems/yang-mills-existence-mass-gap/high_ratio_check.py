"""Connected joins under prescribed deletions, tested by rational inversion."""
from fractions import Fraction as F
from random import Random
from itertools import product

def subsets(J):
    i=J
    while True:
        yield i
        if not i:
            return
        i=(i-1)&J

def logarithm(a):
    # a(J)=sum_{U⊂J with j0∈U} L(U) a(J\U)
    L=[F(0)]
    for J in range(1,len(a)):
        first=J & (-J)
        L.append(a[J]-sum(L[U]*a[J^U] for U in subsets(J) if U!=J and U&first))
    return L

def exponential(L):
    a=[F(1)]
    for J in range(1,len(L)):
        first=J & (-J)
        a.append(sum(L[U]*a[J^U] for U in subsets(J) if U&first))
    return a

rng=Random(8401)
checks=0
for n in range(2,6):
    for trial in range(6):
        g=[F(1)]+[F(rng.randint(50,150),100) for _ in range(2**n-1)]
        A=1
        B=((1<<n)-1)^1 if trial%2 else 2
        p=[g[J]*g[J&~(A|B)] for J in range(2**n)]
        q=[g[J&~A]*g[J&~B] for J in range(2**n)]
        delta=[u-v for u,v in zip(logarithm(p),logarithm(q))]
        assert all(t==0 for u,t in enumerate(delta) if not u&A or not u&B)
        for left,right,sign in [(p,q,1),(q,p,-1)]:
            correction=exponential([t*sign for t in delta])
            for J in range(2**n):
                assert left[J]==sum(correction[U]*right[J^U] for U in subsets(J))
                checks+=1
# A stale assignment changing the effective weights on an untouched
# index invalidates the two-terminal cancellation.
A,B=1,2
p=[F(1)]*8
p[4]=F(3,2)
assert logarithm(p)[4] != 0 and not 4&A and not 4&B
print(checks,'exact deletion comparisons and changed-reference countercontrol')
