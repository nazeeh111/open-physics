"""Dyadic spreading and perimeter controls for marked Wilson paths."""
from fractions import Fraction as Q
from itertools import product


def coefficients():
    stages = deficits = 0
    for a in range(1,16):
        r=2**a
        # Probability a stage traverses a fixed edge, given its position
        # along the varied coordinate and averaging over the two others.
        for i in range(3):
            other_sites=r**i*(r//2)**(2-i)
            # Summed squared tail probabilities at positions r/2,...,2r-1
            def sumsq(n):
                return Q(n*(n+1)*(2*n+1),6)
            mass=(sumsq(r//2)/(r//2)**2+sumsq(r)/r**2)/other_sites
            assert mass<=Q(8,r)
            stages+=1
            deficits+=r>Q(8,r)
    return stages,deficits


def topology():
    tested=0
    for half in range(4):
        R=2**half
        S=(16*R)**2
        for side in (0,1):
            for pattern in range(1<<(half+1)):
                p=(0,0,0)
                points={p}
                for m in range(half+1):
                    s=2**m
                    v=s+(s-1)*((pattern>>m)&1)
                    nxt=(v,3*s-1-v,s+((v-s+side) %s))
                    for j in range(3):
                        for x in range(p[j]+1,nxt[j]+1):
                            p=p[:j]+(x,)+p[j+1:]
                            assert p not in points
                            points.add(p)
                    assert p==nxt
                mirror={(a,b,S-c) for a,b,c in points}
                assert not points & mirror
                assert len(points)+len(mirror)-2+S-2*p[2] <= S+8*R
                tested+=1
    return tested


def check_colors():
    count=0
    for S in range(1,14):
        for H in (16*S,16*S+1,17*S):
            spans=[0, 4*S, 8*S, 12*S]
            for i,j in product(range(4),repeat=2):
                if i==j:
                    continue
                A={(spans[i]+k)%H for k in range(2*S+1)}
                B={(spans[j]+k)%H for k in range(2*S+1)}
                assert A.isdisjoint(B)
                count+=1
    return count


if __name__=="__main__":
    print("axis costs and unsmeared failures:",*coefficients())
    print("monotone connector pairs:",topology())
    print("separated spans:",check_colors())
