"""Finite checks of reflection counts, center twists and discrete spectra."""
from itertools import product
from math import sin,pi
from random import Random


def main():
    R=Random(347443)
    counters=dict(reflections=0, crossed=0, seams=0, twist=0, sums=0, zero=0)
    for H in (4,6,8,12):
        sites=list(product(range(H),repeat=2))
        edges=[(p,tuple((p[i]+(i==d))%H for i in range(2))) for p in sites for d in range(2)]
        for trial in range(4):
            h={p:R.randrange(3) for p in sites}
            for j in range(2):
                for a in range(H):
                    def half(p): return (p[j]-a)%H < H//2
                    def refl(p): return tuple((2*a-1-x)%H if i==j else x for i,x in enumerate(p))
                    def count(v):return sum(v[p]!=v[q] for p,q in edges)
                    cross=[(p,q) for p,q in edges if half(p)!=half(q)]
                    assert len(cross)==2*H
                    assert all(refl(p)==q for p,q in cross)
                    c=sum(h[p]!=h[q] for p,q in cross)
                    old=count(h)
                    A,B=({p:h[p if half(p)==s else refl(p)] for p in sites} for s in (True,False))
                    assert count(A)+count(B)==2*(old-c)
                    counters["reflections"]+=1
                    counters["crossed"]+=c>0
                    counters["seams"]+=len(cross)
        for q in (2,3,4,6):
            if H%q:continue
            for k in product(range(q),repeat=2):
                z=lambda x:sum(t*y for t,y in zip(k,x))%q
                for p,r in edges:
                    assert (z(r)-z(p))%q==k[0 if p[0]!=r[0] else 1]
                    counters["twist"]+=1
    for d in (2,3,4):
        for H in (4,6,8,10,12,16):
            b=[4*sin(pi*x/H)**2 for x in range(H)]
            total=0.
            for f in product(range(H),repeat=d):
                lam=sum(b[x] for x in f)
                r=max(min(x,H-x) for x in f)
                if r==0:
                    assert lam==0
                    counters["zero"]+=1
                    continue
                assert lam+1e-12>=16*r*r/(H*H)
                total+=lam**-.5
            assert total/H**d<1
            counters["sums"]+=1
    print(counters)


if __name__=="__main__":
    main()
