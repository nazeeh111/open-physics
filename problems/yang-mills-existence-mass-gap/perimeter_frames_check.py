"""Perimeter path exchange, terminal spreading, and dyadic count controls."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from math import isqrt


def segment(source,dest):
    a=list(source)
    edges=[]
    for i in range(3):
        while a[i]<dest[i]:
            edges.append((tuple(a),i))
            a[i]+=1
    assert tuple(a)==dest
    return edges


def main():
    count=bad=0
    for r in (2,4,8):
        edges=Counter()
        low=range(r//2,r)
        high=range(r,2*r)
        n=(len(low)*len(high))**3
        for a in product(low,repeat=3):
            for b in product(high,repeat=3):
                edges.update(segment(a,b))
                count+=1
        assert 4*sum(edges.values())==9*r*n
        assert max(edges.values())*r*r<=4*n
        assert sum(v*v for v in edges.values())*r<=9*n*n
        bad+=max(edges.values())*r*r>n
    rng=Random(912)
    paths=0
    for t in range(5):
        R=2**t
        S=16*R*R
        for _ in range(20):
            prev=(0,0,0)
            pieces=[]
            for k in range(t+1):
                r=2**k
                dest=tuple(rng.randrange(r,2*r) for _ in range(3))
                pieces+=segment(prev,dest)
                prev=dest
            x,y,w=prev
            mid=segment(prev,(x,y,S-w))
            tail=[((a,b,S-c-int(i==2)),i) for (a,b,c),i in reversed(pieces)]
            all_edges=pieces+mid+tail
            assert len(all_edges)==len(set(all_edges))==S+2*(x+y)
            assert len(all_edges)<=S+8*R
            assert sorted(i for _,i in pieces)==[0]*x+[1]*y+[2]*w
            paths+=1
    scales=0
    for width in (256,257,1023,1024,4095,4096,8185):
        R=1<<(isqrt(width)//16).bit_length()-1
        for S in (width,2*width,10*width):
            assert F(width* S,R*R)<=1024*S
            assert S*width*R*R<=S*width**2
            scales+=1
    print(count,'independent segment choices,',bad,'overstrong occupancy bounds rejected')
    print(paths,'simple terminal paths,',scales,'anisotropic color and width bounds')


if __name__=='__main__':
    main()
