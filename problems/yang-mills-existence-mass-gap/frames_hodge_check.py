"""Finite combinatorial checks for the frame covering and dyadic singular projections."""
from itertools import product
from fractions import Fraction
from random import Random


def marks(rng):
    # Morton order in a 4D cube of side eight. All dyadic cubes are intervals.
    weights=[rng.randrange(20) for _ in range(8**4)]
    total=0
    counts=[]
    for w in weights:
        new=total+w
        counts.append(new//7-total//7)
        total=new
    comparisons=negative=0
    for i in range(4):
        b=(2**i)**4
        for a in range(0,len(counts),b):
            val=sum(weights[a:a+b])
            assert abs(7*sum(counts[a:a+b])-val)<7
            negative+=abs(7*sum(v//7 for v in weights[a:a+b])-val)>=7
            comparisons+=1
    assert negative
    return comparisons,negative


def isolated(rng):
    # Four widely separated clusters, using dyadic distances in one coordinate.
    A=4
    c=100*A
    points={j*200000+rng.randrange(-32,33) for j in range(4) for _ in range(10)}
    nets=[points]
    parent=[]
    for j in range(1,11):
        cur=[]
        for p in sorted(nets[-1]):
            if not cur or p-cur[-1]>=2**j:
                cur.append(p)
        parent.append({p:min(cur,key=lambda x:(abs(x-p),x)) for p in nets[-1]})
        nets.append(cur)
    checked=runs=0
    for p in points:
        start=None
        for j,S in enumerate(nets+[set()]):
            solo=p in S and all(abs(x-p)>c*2**j for x in S if x!=p)
            if solo and start is None:
                start=j
            if start is not None and not solo:
                r,L=2**start,2**(j-1)
                for x in points:
                    if abs(x-p)<=20*A*L:
                        assert abs(x-p)<2*r
                        checked+=1
                runs+=1
                start=None
    return runs,checked


def centers():
    # Geometric rather than corner centers separate all distinct scales.
    points=failed=0
    for h in (64,99,128,253):
        scales=[]
        r=Fraction(h,8)
        while r>=1:
            scales.append(r)
            r/=2
        for x in range(h):
            def distances(half):
                out=[]
                for r in scales:
                    z=x//r
                    for a in range(z,z+2):
                        if a*r>x+1:
                            continue
                        y=(a+half)*r
                        d=abs(x-y)%h
                        out.append((min(d,h-d),r,y))
                return sorted(out)
            normal=distances(Fraction(1,2))
            for (d,r,p),(e,s,q) in product(normal,repeat=2):
                if p==q:
                    continue
                delta=abs(p-q)%h
                assert min(delta,h-delta)>=min(r,s)/2
            for j in range(1,len(normal)+1):
                subset=normal[:j]
                w=min(r for d,r,p in subset)
                assert all(d>=w/4 for d,r,p in subset[1:])
                assert sum(w/d for d,r,p in subset[1:])<=16
                points+=1
            corners=distances(0)
            if sum(d==0 for d,r,p in corners)>1:
                failed+=1
    assert failed
    return points,failed


if __name__=='__main__':
    rng=Random(20261215)
    print('mark checks and wrong roundings',marks(rng))
    print('runs and enclosed marks',tuple(map(sum,zip(*(isolated(rng) for _ in range(12))))))
    print('projection lists and failed corner grids',centers())
