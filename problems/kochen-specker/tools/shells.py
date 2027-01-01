"""Verify all cases with at most three rays outside the height-two box."""
from shellhost import host,plane,normalize,orth,graph
from collections import Counter
from itertools import combinations,permutations,product,chain
from functools import lru_cache
from pathlib import Path
import lzma,json
if not __debug__:raise SystemExit("Enable assertions")
@lru_cache(None)
def alternatives(v):
    return [normalize(tuple(s*x for s,x in zip(signs,w))) for w in permutations(v) for signs in product((1,-1),repeat=3)]
def orbit(t):
    return min(tuple(sorted(r)) for r in zip(*(alternatives(v) for v in t)))
def needed(R,X):
    H=set(R);D=set(X);high=D-H
    def eligible(v,T):
        q=[x for x in H|set(T) if orth(x,v)]
        return len(q)>2 and any(orth(*e) for e in combinations(q,2))
    pairs={orbit(pair) for pair in combinations(R,2) if not orth(*pair)}
    # With 1 or 2 low vertices, pick a high y and form every possible low
    # neighbour using y and its one old contact. There must be two other
    # new rays. Every low ray has edges to both of them.
    patterns=set()
    for y in high:
        loose={plane(y,w) for w in H}-D
        for x in loose:
            for z in high|loose:
                if z==x or z==y or not orth(x,z):continue
                # Every loose z lies in y's neighbourhood by construction.
                t=x,y,z
                if all(eligible(v,t) for v in t):patterns.add(orbit(t))
    return pairs,patterns
def check(R,mode,extra,lines,*,with_marks=False):
    V=R+list(extra) if mode=='b' else R
    n=len(V);full=(1<<n)-1
    E,T=graph(V);cap=30
    if mode=='c':
        cap=27
        i,j=[V.index(x) for x in extra]
        assert i<j and (i,j) not in E
        E.append((i,j))
    pairs=[(1<<a)|(1<<b) for a,b in E]
    bases=[(1<<a)|(1<<b)|(1<<c) for a,b,c in T]
    witness={};blocks=[]
    for row in lines[:-1]:
        name,*data=row.split()
        if name=='W':
            off,on=map(int,data)
            assert 0<=off<=full and 0<=on<=full and not off&on
            assert all(on&m!=m for m in pairs)
            assert all((on|off)&m for m in bases)
            assert off not in witness
            witness[off]=on
        else:
            assert name=='B'
            x,=map(int,data)
            assert 0<x<=full and x.bit_count()>cap
            blocks.append(x)
    assert lines[-1]==f'E {len(blocks)} {len(witness)}'
    # Minimal sets meeting each large block. Recompute from the blocks
    # alone. No knowledge of the search history is required.
    frontier={0};peak=0
    for C in blocks:
        safe=set();add=[];omit={}
        for m in frontier:
            q=m&C
            if q:
                safe.add(m)
                if q&(q-1)==0:
                    p=m^q
                    omit[p]=omit.get(p,0)|q
            else:add.append(m)
        for m in add:
            bits=C
            d=m
            while True:
                bits&=~omit.get(d,0)
                if not d:break
                d=(d-1)&m
            while bits:
                v=bits&-bits;bits-=v
                safe.add(m|v)
        frontier=safe;peak=max(peak,len(safe))
    assert frontier==set(witness)
    stats=len(blocks),len(witness),peak
    return (stats,witness) if with_marks else stats
def run():
    H,X=host()
    expected=needed(H,X)
    print(len(H),'old vertices',len(expected[0]),'nonorthogonal pair orbits',len(expected[1]),'extension orbits',flush=True)
    assert tuple(map(len,expected))==(59,10)
    pending={'c':expected[0],'b':expected[1],'a':{()}}
    cnt=Counter()
    with lzma.open('cert/shell/small.xz','rt') as f:
        for line in f:
            mode,rows,steps=json.loads(line)
            extra=tuple(map(tuple,rows))
            assert extra in pending[mode]
            b,w,p=check(H,mode,extra,steps)
            pending[mode].remove(extra)
            cnt.update(sets=1,blocks=b,colourings=w);cnt['largest']=max(cnt['largest'],p)
            if cnt['sets']%10==0:print(dict(cnt),flush=True)
    assert all(not v for v in pending.values())
    print('All three-extra cases pass.',dict(cnt))
if __name__=='__main__':run()
