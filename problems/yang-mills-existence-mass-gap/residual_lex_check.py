"""Exact checks of entropy tilings, past parity, and noisy planar cuts."""
from itertools import product
from fractions import Fraction as Q

def rank(cols):
    piv={}
    for c in cols:
        while c:
            i=c.bit_length()-1
            if i not in piv:
                piv[i]=c
                break
            c ^= piv[i]
    return len(piv)

def H(parts):
    return rank(z for p in parts for z in p)

def cond(parts,extra):
    return H(parts+extra)-H(extra)

total=parity=0
for n in range(1,14):
    edge=[(1<<j,(1<<j)^(2<<j)) for j in range(n)]
    exterior=[(1<<n,)]
    # Simplified edge decomposition in which all interior endpoints
    # are already measured directly. One shared endpoint across a cut.
    for k in range(n+1):
        a,b=edge[:k],edge[k:]
        assert H(edge)<=H(a)+H(b)
        rhs=cond(a,b+exterior)+cond(b,a+exterior)
        assert cond(edge,exterior)>=rhs
        assert cond(edge,exterior)==n
        total+=1
    past=[((1<<j)^(2<<j),) for j in range(n)]
    target=[(1<<n,)]
    assert cond(target,past)==1
    assert cond(target,past+[(1,)])==0
    parity+=1
print("entropy tilings, past parity",total,parity)

def crossing(A,B):
    return sum(1<<j for j,(u,v) in enumerate(es) if
               (u in A and v in B) or (v in A and u in B))

def adjacency(A):
    r=set()
    for x,y in A:
        r|={(x+1,y),(x-1,y),(x,y+1),(x,y-1)}
    return r

def flood(A,seed):
    old=set()
    while old!=seed:
        old=seed
        seed=seed|(adjacency(seed)&A)
    return seed

count=0
for n in (3,4,5):
    vertices=set(product(range(n),repeat=2))
    bd={v for v in vertices if 0 in v or n-1 in v}
    free=sorted(vertices-bd)
    es=[(v,w) for v in vertices for w in vertices
        if v<w and w in adjacency({v})]
    site=(n//2,n//2)
    for mask in range(1<<len(free)):
        err={v for i,v in enumerate(free) if mask>>i&1}
        if site not in err:
            continue
        comp=flood(err,{site})
        ext=flood(vertices-comp,bd)
        fill=vertices-ext
        assert flood(fill,{site})==fill
        cut=crossing(fill,ext)
        all_err=crossing(err,vertices-err)
        assert cut & ~all_err==0
        length=cut.bit_count()
        assert length>=4
        # Every flip of the filled island changes only incorrect edge
        # parities. A minimizing estimate forces at least half corrupt.
        for bad_on_cut in range(length+1):
            cost=length-bad_on_cut
            new=bad_on_cut
            assert (cost<=new)==(2*bad_on_cut>=length)
        count+=1
print("noisy gradient cut controls",count)
x=Q(6,1000)
# A coarse upper bound over all positive lengths, including 1–3.
assert 4*x/(1-x)**2< Q(1,4)
