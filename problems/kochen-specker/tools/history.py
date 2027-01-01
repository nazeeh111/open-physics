"""Substitute into the archived formulas, and replay the old candidate exclusions."""
from check import *
import re
from pathlib import Path
from collections import Counter
def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c+6*b*d,a*d+b*c)
def minus(x,y):
    return (x[0]-y[0],x[1]-y[1])
def dot(x,y):
    a,b,c=[mul(i,j) for i,j in zip(x,y)]
    return add(add(a,b),c)
def cross(x,y):
    return tuple(minus(mul(x[i],y[j]),mul(x[j],y[i])) for i,j in [(1,2),(2,0),(0,1)])
def nz(v):return any(c!=(0,0) for c in v)
def substitution(j):
    data=Path(f'ref/library/{j}.json').read_bytes()
    assert hashlib.sha256(data).hexdigest()=={622:'7e5a9229b0f66ed41bd0d5cc0c03cecebc106fd0665439083078d961e3540cd8',713:'5cd5059a26c08b849d637e59cd17751b500fd311f13c9faf75a6f58b3ffc5ec9'}[j]
    o=json.loads(data)
    assert o['reason']=='quantifier-elimination' and o['embeddable'] is False
    s=o['reduce-script']
    rays=json.loads(Path(f'cert/library/real{j}.json').read_text())
    W=[rays[i] for i in o['assignment'][5]]
    assert dot(W[0],W[1])==(0,0)
    assert dot(W[2],W[0])==(0,0) if j==622 else dot(W[3],cross(*W[:2]))==(0,0)
    # These vectors transform by a common rotation and separate nonzero
    # scalings. That preserves every vanishing or nonvanishing tested here.
    def build(t):
        if isinstance(t,int):return W[t]
        return cross(*(build(q) for q in t))
    for i,tree in o['assignment'][6].items():
        w=build(tree)
        assert nz(w) and not nz(cross(rays[int(i)],w))
    def read(expr):
        it=iter(expr)
        def consume():
            ch=next(it)
            if ch=='v':return W[int(next(it))]
            assert ch in ('k','d') and next(it)=='('
            l=consume();assert next(it)==','
            r=consume();assert next(it)==')'
            return (cross if ch=='k' else dot)(l,r)
        z=consume();assert next(it,None) is None
        return z
    lines=re.findall(r'neq(\d+) := (k\S+?);',s)
    assert len(lines)==68
    for k,(i,expr) in enumerate(lines):
        assert int(i)==k and nz(read(expr))
    test=''.join(s[s.index('phi :='):s.index('rlqe')].split())
    start='phi:='+''.join(f'(firstneq{k}neq0orsecondneq{k}neq0orthirdneq{k}neq0)and' for k in range(68))
    assert test.startswith(start)
    a,b,tail=test[len(start):].split('=0and')
    assert tail=='true;' and a.startswith('d(') and b.startswith('d(')
    assert read(a)==read(b)==(0,0)
    print(j,'archived predicates satisfied, 68 nonzero cross products and two zero dot products')
def injections():
    data=Path('ref/library/legacy_candidates.g6').read_bytes()
    assert hashlib.sha256(data).hexdigest()=='e0e1e4c4983c08cd3ee007495520ed4757aaba99efe9d7009087f44a02af2c08'
    source=[decode(g) for g in Path('ref/library/min.g6').read_bytes().splitlines()]
    # Check the five exclusions as part of this short replay.
    lines=Path('cert/library/all.jsonl').read_text().splitlines()
    for k in [1,2,4,5,9]:
        j,mode,p=json.loads(lines[3326+k]);assert (j,mode)==(3327+k,'P')
        geometry(source[k-1],mode,p)
    four=Path('ref/library/four.g6').read_bytes()
    assert hashlib.sha256(four).hexdigest()=='fe86b8ebe9434cc8c9bfdb60634e73bc076e0a3fd3bdd4f11e0190a6b3af72ec'
    add=Path('cert/library/four-maps.txt').read_text().splitlines()
    assert len(add)==len(four.splitlines())==4
    for j,(g,line) in enumerate(zip(four.splitlines(),add),1):
        i,k,*w=map(int,line.split())
        assert (i,k)==(j,1) and len(set(w))==len(w)==10 and 0<=min(w)<=max(w)<20
        h=decode(g);assert len(h)==20
        assert all(w[b] in h[w[a]] for a,L in enumerate(source[0]) for b in L)
    print('Five obstruction proofs and four supplementary graphs checked')
    targets=[decode(g) for g in data.splitlines()]
    assert len(targets)==12339
    seen=set();hits=Counter();uses=Counter();orders=Counter()
    proof=Path('cert/library/legacy-maps.txt').read_text().splitlines()
    for line in proof:
        q,r,*w=map(int,line.split());j=abs(q)
        assert 1<=j<=len(targets) and 1<=r<=len(source)
        g=source[r-1];h=targets[j-1]
        assert len(g)==len(w)==len(set(w)) and all(0<=i<len(h) for i in w)
        assert all(w[k] in h[w[i]] for i,L in enumerate(g) for k in L)
        if q<0:
            assert r in (622,713) and (j,r) not in seen
            seen.add((j,r));hits[r]+=1
        else:
            assert r<=9 and j not in seen
            seen.add(j);uses[r]+=1;orders[len(h)]+=1
    assert sum(uses.values())==len(targets)
    print('Historical graphs',len(targets),'by order',dict(orders))
    print('Verified injections of valid records',dict(sorted(uses.items())))
    print('Additionally contain disputed records (lower bounds)',dict(hits))
    modern={j:decode(g) for n,j,g in inputs() if n==27 and j in (40,363)}
    for j,w in [(40,(23,4,1,7,8,20,9,5,13,6,26,3,24,0)),
                (363,(25,7,20,6,1,0,23,18,3,21,22,5,26,9))]:
        h=modern[j]
        assert len(h)==27 and len(set(w))==len(w)==len(source[712]) and min(w)>=0 and max(w)<27
        assert all(w[k] in h[w[i]] for i,L in enumerate(source[712]) for k in L)
        print('Order 27 candidate',j,'contains disputed record 713')
if __name__=='__main__':
    import legacy
    legacy.main()
    for row in (622,713):substitution(row)
    injections()
