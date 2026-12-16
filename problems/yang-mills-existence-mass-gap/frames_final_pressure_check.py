"""Exact center-chain controls for the weak second endpoint."""
from fractions import Fraction as Q
from itertools import combinations, product


def free_axes():
    chains = total = 0
    for d in (3,4):
        axes=tuple(range(d+1))
        faces={j:list(map(set,combinations(axes,j))) for j in range(3,d+2)}
        for k in range(1,d):
            for dims in combinations(range(3,d+2),k):
                for chain in product(*(faces[j] for j in dims)):
                    if any(not x < y for x,y in zip(chain,chain[1:])):
                        continue
                    horiz=[f-{d} for f in chain]
                    first=sorted(horiz[0])[:2]
                    assert len(first)==2
                    for h in horiz[1:]:
                        first.append(next(iter(h - set(first))))
                    assert len(first)==k+1
                    chains+=1
                    total+=sum(len(f) for f in horiz)
    return chains,total


def profile():
    total=0
    for N in (1,2,3,4,6,11,16,31,32,63,127):
        h=sum(Q(1,i+1) for i in range(N+1))
        acc=sum(Q(1,(1+l)*(1+m)) for l in range(N+1) for m in range(l+1))
        assert 2*acc==h*h+sum(Q(1,(1+i)**2) for i in range(N+1))
        assert acc<=h*h
        total+=(N+1)*(N+2)//2
    return total


def remove_top():
    tested=0
    for row in product(range(4), repeat=6):
        residual=sum(row)-max(row)
        pairs=sum(row[i]*row[j] for i in range(6) for j in range(6) if i!=j)
        assert residual**2<=pairs
        tested+=1
    return tested


def vertical_counterexample():
    # Fixed-distance vertical line along an arbitrarily tall vertical simplex.
    n=0
    for r in (16,32,64,128,256):
        a=Q(4)
        actual=Q(r,a*a)
        claimed=1/a
        assert actual/claimed==Q(r,4)
        n+=1
    return n


if __name__=='__main__':
    print("free-axis chains and total dimensions:",*free_axes())
    print("triangular weights:",profile())
    print("one-term removals:",remove_top())
    print("vertical tests:",vertical_counterexample())
