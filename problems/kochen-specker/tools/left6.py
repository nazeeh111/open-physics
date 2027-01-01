"""Small subsets of the height-two box and the contacts they can force."""
import json,lzma,sys,subprocess,re
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from outercheck import H,X,BASE,rows,pair
from shells import orbit,alternatives
from shellhost import orth,plane
if not __debug__:raise SystemExit('Enable assertions.')
def shifts():
    perm=list(zip(*(alternatives(v) for v in H)))
    return sorted({tuple(H.index(v) for v in p) for p in perm})
def image(m,p):
    return sum(1<<i for j,i in enumerate(p) if (1<<j)&m)
def check(records):
    stream=[]
    for _,V,cap,one,off,r in records:
        assert len(V)==len(set(V)) and 0<=one<1<<len(V) and 0<=off<1<<len(V)
        stream.append(f'{len(V)} {cap} {one} {off}\n')
        stream.extend(f'{a} {b} {c}\n' for a,b,c in V)
        for i,s in enumerate(r):
            if i==len(r)-1:assert re.fullmatch(r'E \d+ \d+',s)
            else:assert re.fullmatch(r'B \d+|W \d+ \d+',s)
            stream.append(s+'\n')
    p=subprocess.run(['scratch/pinned'],input=''.join(stream),text=True,check=True,capture_output=True)
    *res,end=p.stdout.splitlines()
    assert re.fullmatch(fr'END {len(records)} sets \d+ blocks \d+ colourings \d+ peak',end)
    print(end,flush=True)
    small=[]
    for line in res:
        word,idx,s=line.split()
        assert word=='SMALL' and 1<=int(idx)<=len(records)
        label,V,t,one,off,r=records[int(idx)-1]
        m=int(s)
        assert 0<m<1<<len(V) and m.bit_count()<=t
        small.append((label,m))
    return small
def expand(small):
    G=shifts()
    assert len(G)==24
    zero=set();unavoidable=set()
    for (kind,points),m in small:
        for p in G:
            key=tuple(sorted(p[j] for j in points))
            w=image(m,p)
            assert all(w>>i&1 for i in key)
            if kind=='yes':zero.add((key[0],w))
            elif kind=='hit':unavoidable.add((key,w))
            else:raise AssertionError
    forbidden={tuple(sorted((a,b))) for (a,m),(b,n) in combinations(zero,2) if a!=b and (m|n).bit_count()<=24 and orth(H[a],H[b])}
    outside=[(a,b) for a,b in forbidden if plane(H[a],H[b]) not in H]
    print('Fixed zeros',len(zero),'simultaneous perpendicular pairs',len(forbidden),'outside normals',outside[:5],flush=True)
    print('Unavoidable pair records',len(unavoidable),flush=True)
    # A complete two-by-two family contains two disjoint pairs.
    joined=[]
    for (a,m),(b,n) in combinations(unavoidable,2):
        if set(a).isdisjoint(b) and (m|n).bit_count()<=24:joined.append((a,b,m|n))
    print('Disjoint unavoidable pairs',len(joined),joined[:3],flush=True)
    for (a,b),(c,d),s in joined:
        for e,f in [((a,c),(b,d)),((a,d),(b,c))]:
            e,f=tuple(sorted(e)),tuple(sorted(f))
            for g,q in unavoidable:
                if g!=e or (s|q).bit_count()>24:continue
                for h,t in unavoidable:
                    if h==f:assert (s|q|t).bit_count()>24, (a,b,c,d,s,q,t)
    assert not forbidden
    print('No two-by-two family of unavoidable pairs and no new normal with two fixed zeros.',flush=True)
def first():
    P=sorted({orbit(v) for v in combinations(H,2)})
    I={H.index(orbit([v])[0]) for v in H}
    pending={('yes',i) for i in I}|{('hit',i) for i in range(len(P))}|{('supply',49),('supply',50)}
    V=H+pair()
    records=[]
    for (kind,j),proof in rows('restrictions'):
        pending.remove((kind,j))
        if kind=='yes':records.append(((kind,(j,)),H,24,1<<j,0,proof))
        elif kind=='hit':
            a,b=map(H.index,P[j])
            records.append(((kind,(a,b)),H,24,0,(1<<a)|(1<<b),proof))
        else:records.append(((kind,(j,)),V,27,0,1<<j,proof))
    assert not pending
    small=check(records)
    print('Small blocks',dict(Counter((k,m.bit_count()) for (k,u),m in small)))
    assert all(k!='supply' for (k,u),m in small)
    expand(small)
def residual():
    p=subprocess.run(['scratch/outer3all'],text=True,capture_output=True,check=True)
    groups=set()
    for row in p.stdout.splitlines():
        a=list(map(int,row.split()))
        assert len(a)==9
        groups.add(tuple(tuple(a[k:k+3]) for k in (0,3,6)))
    expected=set((t,j) for t in groups for j in range(52))
    print('Irreducible three-ray cases',len(groups),flush=True)
    rec=[]
    for (raw,j),info in rows('residual'):
        t=tuple(map(tuple,raw));expected.remove((t,j))
        rec.append(((t,j),H+list(t),27,0,1<<j,info))
        if len(rec)==52:
            assert {k for k,*_ in rec}=={(t,j) for j in range(52)}
            small=check(rec)
            for ((t1,a),f),((t2,b),g) in combinations(small,2):
                assert t1==t2
                if a!=b:assert (f|g).bit_count()>27
            rec.clear()
    assert not expected and not rec
    print('At most one forced mark through 27 in each three-ray case.',flush=True)
if __name__=='__main__':
    if '--residual' not in sys.argv:first()
    if '--first' not in sys.argv:residual()
