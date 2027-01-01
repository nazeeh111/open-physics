"""An independent exact check of Round 38, example D.

The polynomial only needs a root inside the specified rational interval.
Reducing dot products and bounding nonzero residuals there avoids any
assumption of irreducibility, a particular embedding or decimal accuracy.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from rings import colour, triples

if not __debug__:
    raise SystemExit("Run without -O.")
poly=(1,0,-10,0,7,0,-30,0,121)
lo=Q('-0.66573719390497642749318150550')
hi=Q('-0.66573719390497642749318150548')


def evaluate(v,x):
    t=0
    for a in reversed(v):
        t=t*x+a
    return t


def vanishes(v):
    r=list(map(Q,v))
    for h in reversed(range(8,len(r))):
        k=r[h]/121
        for j,b in enumerate(poly):
            r[h-8+j]-=k*b
        assert r[h]==0
    if not any(r):
        return True
    a=b=0
    for d in reversed(r[:8]):
        z=(lo*a,lo*b,hi*a,hi*b)
        a=min(z)+d
        b=max(z)+d
    assert b<0 or a>0, "unresolved interval"
    return False


def sum_products(terms):
    result=[Q(0)]*15
    for sign,u,v in terms:
        for i,a in enumerate(u):
            if a:
                for j,b in enumerate(v):
                    if b:
                        result[i+j]+=sign*a*b
    return result


def parse():
    rays=[]
    required=[]
    rows=(Path('scratch/round38')/'ten-on-25.txt').read_text().splitlines()
    assert rows[2].split()[0]=='M' and rows[3]=='v 0'
    assert [121*Q(w) for w in rows[2].split()[1:]]==list(poly)
    for line in rows[4:]:
        if line.startswith('ray '):
            key,*pieces=line.split('|')
            assert key.strip()==f'ray {len(rays)}' and len(pieces)==3
            coords=tuple(tuple(map(Q,a.split())) for a in pieces)
            assert all(len(x)==8 for x in coords)
            rays.append(coords)
        else:
            tag,*ids=line.split()
            assert tag=='base'
            required.append(tuple(sorted(map(int,ids))))
    assert len(rays)==26 and len(required)==len(set(required))==10
    assert set().union(*map(set,required))==set(range(1,26))
    return rays,required


def independent(G,T):
    # A second search with no recursion or unit propagation.
    marks={1}
    for B in T:
        next_set=set()
        for state in marks:
            if any((state>>i)&1 for i in B):
                next_set.add(state)
            else:
                for i in B:
                    if all(not (state>>j)&1 for j in G[i]):
                        next_set.add(state|(1<<i))
        marks=next_set
    return marks


def main():
    assert lo<hi and evaluate(poly,lo)*evaluate(poly,hi)<0
    rays,T=parse()
    G=[set() for _ in rays]
    for v in rays:
        assert any(not vanishes(x) for x in v)
    for i,j in combinations(range(len(G)),2):
        v,w=rays[i],rays[j]
        assert any(not vanishes(sum_products([(1,v[a],w[b]),(-1,v[b],w[a])]))
                   for a,b in combinations(range(3),2))
        if vanishes(sum_products([(1,a,b) for a,b in zip(v,w)])):
            G[i].add(j)
            G[j].add(i)
    B=triples(G)
    assert set(T)<=set(B) and all(0 in t for t in set(B)-set(T))
    assert sum(map(len,G))==104 and len(B)==11 and len(G[0])==4
    assert sum(bool(set(t)&G[0]) for t in T)==6
    assert Counter(Counter(i for t in T for i in t).values())=={1:20,2:5}
    assert colour(G,T,frozenset({0})) is None and not independent(G,T[::-1])
    witness=colour(G,B)
    assert witness and 0 not in witness and all(not G[x]&witness for x in witness)
    assert all(len(witness.intersection(t))==1 for t in B)
    print('26 real rays, 52 perpendicular pairs, 11 bases. The pole is forced to zero.')
    print('Six of the ten bases away from the pole meet its plane. A colouring is',sorted(witness))
    for b in T:
        U=[t for t in T if t!=b]
        marks=colour(G,U,frozenset({0}))
        assert marks and all(not G[x]&marks for x in marks)
        assert all(len(marks.intersection(t))==1 for t in B if t!=b)
        assert sum(1<<i for i in marks) in independent(G,U[::-1])
        print('Omit',b,'then mark',sorted(marks))


if __name__=='__main__':
    main()
