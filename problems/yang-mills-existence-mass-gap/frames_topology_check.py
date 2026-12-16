"""Exact checks for chart rounding, the codimension loss and ordinate gaps."""
from fractions import Fraction as F
from itertools import product
from random import Random

def score(a,h):
    b=max(0,sorted(a,reverse=True)[h])
    u=[max(0,x-b) for x in a]
    q=max(u)
    if not q: return q,None
    return q,[F(x,sum(u)) for x in u]

def l1(a,b): return sum(abs(x-y) for x,y in zip(a,b))

rng=Random(412)
pairs=shared=changes=tied=0
for h in (2,4):
    n=h+3
    for _ in range(2400):
        x=[rng.randrange(-5,16) for i in range(n)]
        y=[z+rng.randrange(-2,3) for z in x]
        q,w=score(x,h)
        p,v=score(y,h)
        r=max(abs(z-z1) for z,z1 in zip(x,y))
        assert abs(q-p)<=2*r
        if w is None or v is None:
            tied+=1
            continue
        pairs+=1
        assert sum(w)==sum(v)==1
        assert sum(bool(a) for a in w)<=h
        assert sum(bool(a) for a in v)<=h
        assert l1(w,v)*q<=4*n*r
        if l1(w,v)<1:
            z=[min(a,b) for a,b in zip(w,v)]
            assert sum(z)==1-l1(w,v)/2
            e=[t/sum(z) for t in z]
            assert l1(w,e)<=l1(w,v) and l1(v,e)<=l1(w,v)
            shared+=1
            changes+=any((a>0)!=(b>0) for a,b in zip(w,v))

counts=0
for h in (2,4):
    assert F(9,8)*h<5
    for k in (3,4,5):
        for b0 in [tuple(range(h+1)),(0,)*(h+1)]:
            for d in (0,1):
                # Fix the first score. All other h must be within d.
                near=0
                for t in product(range(k),repeat=h+1):
                    s=[a+b for a,b in zip(t,b0)]
                    near+=max(s)-min(s)<=d
                assert near<=k*(2*d+1)**h
                if d==0 and not max(b0): assert near==k
                counts+=1
# Failure of replacing h=4 by h=3 in a three-dimensional net union bound.
for j in range(1,51):
    net=2**(3*j)
    assert net*j*j*F(1,2)**(4*j)==j*j*F(1,2)**j
    assert net*F(1,2)**(3*j)==1
# Failure of taking h=4 and using a Stiefel matrix with only 3 extra columns.
# A row's distance to the other rows then has 4-dimensional small-ball tail.
for m in range(1,51):
    assert sum(2**(4*j)*F(1,2)**(4*j) for j in range(m))==m
print('pairs',pairs,'shared',shared,'active-set changes',changes,'ties',tied,
      'codimension tests',counts,'critical-exponent controls',100)
