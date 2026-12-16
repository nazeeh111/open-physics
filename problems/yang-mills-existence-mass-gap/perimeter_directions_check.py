"""Exact connector incidence checks in the two-offset Wilson construction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def concat(w):
    return tuple(inc for block in w for inc in block)


def stage(start,target):
    return tuple(tuple([i]*(target[i]-start[i])) for i in range(3))


def walk(start,word):
    pts = [start]
    for i in word:
        z = list(pts[-1])
        axis = abs(i)-1
        z[axis] += 1 if i>0 else -1
        pts.append(tuple(z))
    return pts


def increments(seq):
    return tuple(i+1 for i in concat(seq))


def stage_moments():
    checks = n = 0
    for r in (2,4,8):
        counts = Counter()
        sites = 0
        for x in product(range(r//2,r),repeat=3):
            for y in product(range(r,2*r),repeat=3):
                pts = walk(x,increments(stage(x,y)))
                assert pts[-1] == y
                counts.update(zip(pts,pts[1:]))
                sites += 1
        assert max(counts.values())*r*r <= 4*sites
        total = sum(Q(v,sites)**2 for v in counts.values())
        assert total <= Q(24,r)
        checks += sites
        n += len(counts)
    return checks,n


def sort_targets():
    checks = changes = 0
    rng = Random(81)
    for p in range(1,8):
        R = 2**p
        S = (16*R)**2
        for _ in range(60):
            x = (0,0,0)
            blocks = []
            for j in range(p+1):
                r = 2**j
                y = tuple(rng.randrange(r,2*r) for _ in range(3))
                blocks.extend((i,len(w)) for i,w in enumerate(stage(x,y)))
                x = y
            u,v,w=x
            path = tuple(i+1 for i,m in blocks for _ in range(m))
            pts = walk((0,0,0),path)
            refl = [(a,b,S-c) for a,b,c in pts[::-1]]
            assert pts[-1]==(u,v,w) and refl[0]==(u,v,S-w)
            assert len(set(pts+refl)) == len(pts)+len(refl)
            assert S-2*w+2*len(path) == S+2*u+2*v <= S+8*R
            swapped = 0
            for i in range(len(blocks)):
                for j in range(1,len(blocks)-i):
                    if blocks[j-1][0]>blocks[j][0]:
                        blocks[j-1],blocks[j] = blocks[j],blocks[j-1]
                        swapped += 1
            assert swapped <= 9*(p+1)**2
            flat = tuple(i+1 for i,m in blocks for _ in range(m))
            assert flat == (1,)*u+(2,)*v+(3,)*w
            assert S-2*w+w+w == S
            # An unreflected second connector would end at S+w instead of S-w.
            changes += S+w != S-w
            checks += 1
    return checks,changes


def exchange():
    checks=missing=0
    for r in (1,2,4,8):
        for u,v,w in product(range(r,2*r),range(r,2*r),range(2*r,4*r)):
            A=walk((0,0,0),(3,)*w + (1,)*u + (2,)*v)
            B=walk((0,0,0),(1,)*u + (3,)*w + (2,)*v)
            assert A[-1]==B[-1]
            missing += A[-1] != (u,v,(w-2*r+1)%(2*r)+2*r)
            checks += 1
    return checks,missing


if __name__ == "__main__":
    print("stage pairs, mean multiplicity entries:", *stage_moments())
    print("sorted monotone arms, incorrect terminal orientation:", *sort_targets())
    print("coincident displaced centers, incorrect offset:", *exchange())
