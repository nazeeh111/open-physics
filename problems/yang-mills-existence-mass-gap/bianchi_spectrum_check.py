"""Finite propagation and trace-winding checks for Bianchi Gram operators."""
from itertools import permutations, product
from fractions import Fraction as Q
from random import Random

def rp(v,w):
    return tuple(x+y for x,y in zip(v,w))
def sub(v,w):
    return tuple(x-y for x,y in zip(v,w))
def sc(c,v):
    return tuple(c*x for x in v)


def propagation():
    # Use signed proper permutations for adjoint rotations, fourth roots
    # of unity on temporal crossings, and exact integer arithmetic on C^3.
    rots = []
    for p in permutations(range(3)):
        s = 1 if p in ((0,1,2),(1,2,0),(2,0,1)) else -1
        for u,v in product((-1,1),repeat=2):
            rots.append((p,(u,v,s*u*v)))
    rng = Random(1069)
    trials = rejects = 0
    for twist in (1,-1,1j,-1j):
        for _ in range(45):
            def vec():
                return tuple(complex(rng.randrange(-7,8),rng.randrange(-7,8)) for _ in range(3))
            def rotation(u,x):
                p,s=u
                return tuple(s[i]*x[p[i]] for i in range(3))
            def inverse(u,x):
                p,s=u
                return tuple(s[p.index(i)]*x[p.index(i)] for i in range(3))
            # j at x and incoming predecessor x-e_j are handled separately.
            div = vec()
            prev4 = vec()
            true4 = rp(div,sc(1/twist,prev4))
            pred4 = true4
            bad4 = true4
            for _ in range(3):
                link = rng.choice(rots)
                for end in (0,1):
                    u4,uj,g = (rng.choice(rots) for _ in range(3))
                    a4,aj,a4p,here = (vec() for _ in range(4))
                    d = rp(aj,rotation(uj,a4p))
                    f = sub(rp(a4,sc(twist,rotation(u4,here))),rotation(g,d))
                    rec = sc(1/twist,inverse(u4,rp(sub(f,a4),rotation(g,d))))
                    bad = inverse(u4,rp(sub(f,a4),rotation(g,d)))
                    assert here==rec
                    fold = (lambda v: inverse(link,v)) if end else (lambda v: sc(-1,v))
                    true4 = rp(true4,fold(here))
                    pred4 = rp(pred4,fold(rec))
                    bad4 = rp(bad4,fold(bad))
            assert pred4==true4
            trials += 1
            rejects += int(bad4!=true4)
    return trials,rejects


def anchors():
    count=0
    for n in range(8,75):
        for l in range(2,n+1):
            a = list(range(0,n,l))
            assert Q(len(a),n) <= Q(2,l)
            assert max(y-x for x,y in zip(a,a[1:]+[n]))<=l
            assert len(a)==(n+l-1)//l
            count += 1
    return count


def winding():
    tested=failed=0
    for n in range(8,90):
        ways = {0:1}
        for j in range(1,(n+1)//2+1):
            ways={i:sum(ways.get(i-d,0) for d in (-2,-1,0,1,2))
                  for i in range(-2*j,2*j+1)}
            if j<=n//4:
                assert all(t==0 or t%n for t in ways)
                tested+=1
            elif j==(n+1)//2:
                assert ways[n]>0
                failed+=1
    return tested,failed


if __name__=='__main__':
    print(*propagation(),'propagations and wrong-twist rejections')
    print(anchors(),'anchor placements')
    print(*winding(),'no-winding controls and longer-power failures')
