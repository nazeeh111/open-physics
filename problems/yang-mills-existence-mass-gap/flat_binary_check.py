"""Exact dyadic one-bit occupancy and shifted panel multiplicities."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q

def panel(d,v,t):
    counts=Counter(tuple(x+y for x,y in zip(offset,(i,j)+(0,)*(d-2)))
                   for offset in product(range(v),repeat=d)
                   for i in range(t) for j in range(v))
    assert max(counts.values())<=v*v
    assert len(counts)<=(t+v)*(2*v)*v**(d-2)
    return len(counts)
def prefix(d,e):
    labels=[(1<<u,i) for u in range(e) for i in range(d)]
    cnt=0
    bad=0
    for b,(u,i) in enumerate(labels):
        for j in range(b+1,len(labels)+1):
            t=labels[j][0] if j<len(labels) else 1<<e
            history=labels[:b]+labels[b+1:j]
            widths=[sum(axis==a for _,axis in history) for a in range(d)]
            assert max(widths)-min(widths)<=2
            supp=1<<len(history)
            assert t**d<=2*supp
            bad+=int(t**d>supp)
            if e<=2:
                actual=Counter(tuple(sum(bit*r for bit,(r,a) in zip(bits,history) if i==a)
                         for i in range(d)) for bits in product((0,1),repeat=len(history)))
                assert len(actual)==supp and max(actual.values())==1
            cnt+=1
    return cnt,bad
def endpoint(d):
    p=Q(d,2)
    for h in range(11,51):
        p0=p-Q(1,h)
        inverse=Q(3,2)-1/p0
        alpha=2-d+(d-1)*inverse
        kappa=d*(1/p0-1/p)
        assert alpha>0 and kappa>0
        assert alpha+inverse-Q(d,2)==-kappa
    return 40
if __name__=='__main__':
    print('panel counts',sum(panel(d,v,t) for d in (2,3,4)
          for v in (1,2,4) for t in (v,2*v,3*v)))
    rows=[prefix(d,e) for d in (2,3,4) for e in range(1,10)]
    print('prefix tests and losses without factor two',sum(x for x,y in rows),sum(y for x,y in rows))
    print('endpoint powers',sum(endpoint(d) for d in (3,4)))
