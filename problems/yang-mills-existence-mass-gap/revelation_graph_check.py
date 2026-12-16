"""Finite exact witness of nonabelian bridge detection and erasure slopes."""
from itertools import product
from fractions import Fraction as Q


def multiply(g,h):
    return ((g[0]+(-1)**g[1]*h[0])%3,(g[1]+h[1])%2)


def inverse(g):
    return ((-(-1)**g[1]*g[0])%3,g[1])


def chi(g):
    # Faithful two-dimensional real character of the dihedral group.
    if g[1]: return 0
    return 2 if not g[0] else -1


def bridges():
    G=list(product(range(3),range(2)))
    active=total=0
    for A,B in product(G,repeat=2):
        values=[]
        for e in G:
            z=multiply(multiply(multiply(A,e),B),inverse(e))
            values.append(chi(z))
        active+=len(set(values))>1
        total+=1
    assert active>0
    # Same computation in a commutative translation group.
    assert all(len({(a+e+b-e)%7 for e in range(7)})==1
               for a,b in product(range(7),repeat=2))
    return total,active


def peel(edges):
    out=set(edges)
    changed=True
    while changed:
        counts={}
        for a,b in out:
            counts[a]=counts.get(a,0)+1
            counts[b]=counts.get(b,0)+1
        new={(a,b) for a,b in out if counts[a]>1 and counts[b]>1}
        changed=(new!=out)
        out=new
    return out


def erasure():
    # Two squares joined by one edge. The joining edge survives exactly
    # when both cycles are entirely revealed.
    edges=[(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)]
    e=(0,4)
    tests=0
    for p in (Q(1,4),Q(1,2),Q(3,4),Q(7,8)):
        mass=Q(0)
        for slots in product((0,1),repeat=8):
            S=[edges[j] for j,x in enumerate(slots) if x]
            if e in peel(S+[e]):
                mass+=p**len(S)*(1-p)**(8-len(S))
            tests+=1
        assert mass==p**8
    return tests


def chain():
    for n in range(1,201):
        for p in (Q(1,9),Q(1,36),Q(1,72)):
            assert 18**n*p**(n+1)==p*(18*p)**n
            if p<=Q(1,36):
                assert 18**n*p**(n+1)<=Q(1,2)**n
        assert (n+18)//19>=Q(n,19)
    return 200


if __name__=="__main__":
    print("cycle pairs, detected relative orientations",*bridges())
    print("peeling masks, path lengths",erasure(),chain())
