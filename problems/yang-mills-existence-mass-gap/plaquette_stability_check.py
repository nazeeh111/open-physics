"""Finite controls for the semialgebraic stability argument."""
from itertools import product, permutations
from fractions import Fraction as Q


def shells():
    total=0
    for n in range(5):
        sites=[s for s in product(range(n+1),repeat=4) if sum(s)<=n]
        assert len(sites)==(1,5,15,35,70)[n]
        total+=len(sites)
    return total


def finite_test():
    # Noncommutative finite control. If one varies a separate conjugator
    # on each edge, every assignment obeying the triangle relation must
    # be central. With only a common conjugator this fails.
    G=list(permutations(range(3)))
    I=G[0]
    def mul(x,y): return tuple(x[i] for i in y)
    def inv(x): return tuple(x.index(i) for i in range(3))
    def act(h,x): return mul(h,mul(x,inv(h)))
    hits=bad=count=0
    for x,y in product(G,repeat=2):
        z=inv(mul(x,y))
        good=True
        for h in G:
            assert mul(act(h,x),mul(act(h,y),act(h,z)))==I
            if mul(act(h,x),mul(y,z))!=I or mul(x,mul(act(h,y),z))!=I:
                good=False
            count+=1
        assert good == (x==y==z==I)
        hits+=int(good)
        bad+=int(not good)
    return count,hits,bad


def branches():
    # Factor off an extraneous T-power before using the constant term.
    checks=0
    for p in range(-50,51):
        if p==0: continue
        x=Q(p,51)
        k=x*x/(1+x*x)
        assert k**4*((1+x*x)*k-x*x)==0
        assert x*x<=2*k
        checks+=1
    return checks


if __name__=='__main__':
    print(shells(),'sites across five forward shells')
    print(*finite_test(),'factor tests, central and wrong-conjugator alternatives')
    print(branches(),'factored constant-term controls')
