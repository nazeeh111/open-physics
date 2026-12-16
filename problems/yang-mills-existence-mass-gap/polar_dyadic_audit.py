"""Exact dyadic Galerkin identities for a noncommuting compression."""
from fractions import Fraction as Q
from random import Random


def vector(a,b,c=1):
    return [x+c*y for x,y in zip(a,b)]


def had(a,b):
    return [x*y for x,y in zip(a,b)]


def dot(a,b):
    return sum(had(a,b))


def solve(A,b):
    rows = [[Q(x) for x in r]+[Q(y)] for r,y in zip(A,b)]
    for i in range(len(b)):
        pivot = rows[i][i]
        assert pivot > 0
        rows[i] = [x/pivot for x in rows[i]]
        for j in range(len(b)):
            if i != j:
                rows[j] = vector(rows[j],rows[i],-rows[j][i])
    return [r[-1] for r in rows]


def test():
    rng=Random(17)
    l=[1,2,3,4,7,12,15,17,34,71,97,201]
    n=len(l)
    # Discrete overlapping weights on dyadic bands. Only the algebraic
    # compact-support identity is used here, not a derivative estimate.
    chi=[]
    for j in range(9):
        def hat(t):
            return max(Q(0),min(Q(t,2**j)*2-1,2-Q(t,2**j)))
        chi.append([hat(t) for t in l])
    assert all(sum(v)==1 for v in zip(*chi))
    counts=wrong=no_comm=0
    for _ in range(5):
        a=[[rng.randint(-4,4) for _ in l] for _ in l]
        B=[[dot(x,y)+int(i==j) for i,x in enumerate(a)] for j,y in enumerate(a)]
        def apply(z):
            return [dot(r,z) for r in B]
        v=[rng.randint(1,10) for x in l]
        for m in range(1,n+1):
            u=solve([r[:m] for r in B[:m]],v[:m])+[Q(0)]*(n-m)
            Bu=apply(u)
            assert Bu[:m] == v[:m]
            if m<n:
                no_comm+=Bu[m:]!=v[m:]
            for c in chi:
                w=had(c,u)
                if not any(w):
                    continue
                x2=dot(w,apply(w))
                base=dot(w,had(c,v))
                corr=Q(0)
                for d in chi:
                    y=had(d,u)
                    corr+=dot(w,vector(apply(had(c,y)),had(c,apply(y)),-1))
                assert x2==base+corr
                wrong+=x2!=base
                counts+=1
    assert wrong and no_comm
    # Two consecutive levels with a sharp cutoff: B=I+R^2 times
    # a two-by-two matrix of diagonal 1+eps and off-diagonal 1+eps*c,
    # |c|<=1 for the normalized time bump. Take eps=1/2.
    for R in (1024,2048,2**20):
        lower=Q(R**2,2+3*R**2)
        assert lower>Q(1,4)
        # a Lipschitz cutoff changes by <= 1/R over this pair instead
        assert lower/R < Q(1,R)
    print(f"Galerkin identities {counts}, omitted-commutator failures {wrong}, nonzero complements {no_comm}")
    print("Three sharp-cutoff lower bounds passed")


if __name__=='__main__':
    test()
