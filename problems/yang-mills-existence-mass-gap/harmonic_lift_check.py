"""Finite controls for profiles, subdivision, and displacement cancellation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def split(a):
    return (a//2,a-a//2) if a>1 else (1,)


def rectangles():
    count=0
    for a,b in product(range(1,23),repeat=2):
        level=Counter({(a,b):1})
        s=max(a,b)
        j=0
        while level:
            assert sum(t*x*y for (x,y),t in level.items())<=a*b
            assert sum(level.values())<=4**j
            assert max(max(u) for u in level)*2**j<=2*s
            count+=1
            child=Counter()
            for (x,y),t in level.items():
                if x==y==1:
                    continue
                for u in product(split(x),split(y)):
                    child[u]+=t
            level=child
            j+=1
    return count


def dyadic():
    # Use scale indices multiples of sixteen for exact square roots and
    # two loss exponents. The ratios test both ends of the profile.
    count=0
    for n_exp in range(1,20):
        n=2**(16*n_exp)
        def p(j):
            return 2**min(j,n_exp-j)
        q=n**3
        for sj in range(n_exp+1):
            s=2**(16*sj)
            lo=sum(2**(8*k)*p(k) for k in range(sj+1))
            target=2**(8*sj)*p(sj)
            assert lo<=2*target
            hi=F()
            for uj in range(3*n_exp):
                eta=F(1,2**uj)+F(1,2**abs(n_exp-uj))
                hi+=min(1,F(s,2**(16*uj)))*2**(8*uj)/eta
            assert hi<=2*target
            assert F(s*s,q*q)<=F(s,n**5)
            assert s**4<=n**5*s
            count+=1
    return count


def sides():
    count=0
    for size in (9,10,11):
        for width in range(1,size//4+1):
            for long in range(1,size//4+1):
                omit=set((j,0) for j in range(long))
                for a,b in product(range(size),repeat=2):
                    if a==b==0:
                        continue
                    if (a and min(a,size-a)<2*long+2) or (b and min(b,size-b)<2*width+2):
                        continue
                    omit2={((a+j)%size,b) for j in range(long)}
                    assert not omit&omit2
                    assert not any((x,(y+shift)%size) in omit2 for x,y in omit for shift in (-1,1))
                    assert not any((x,(y+width)%size) in omit2 for x,y in omit)
                    count+=1
    return count


if __name__=="__main__":
    print("subdivision layers",rectangles(),"dyadic profile tests",dyadic())
    print("side exclusions",sides())
