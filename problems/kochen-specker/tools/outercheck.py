"""Check finite extensions and the small obstructions used for free triples."""
import os,json,lzma,subprocess,re,sys
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
from shells import orbit
from shellhost import host,graph,orth,plane
if not __debug__:raise SystemExit('Assertions required')
H,X=host();BASE=Path('cert/shell')
def run(records):
    n=0
    stream=[]
    for label,V,cap,omit,data in records:
        n+=1
        assert -1<=omit<len(V) and len(set(V))==len(V)
        stream.append(f"{len(V)} {cap} {omit}\n")
        stream.extend(f'{x} {y} {z}\n' for x,y,z in V)
        for i,row in enumerate(data):
            if i==len(data)-1:assert re.fullmatch(r'E \d+ \d+',row)
            else:assert re.fullmatch(r'W \d+ \d+|B \d+',row)
            stream.append(row+'\n')
    q=subprocess.run(['scratch/omission'],input=''.join(stream),text=True,capture_output=True,check=True)
    *extra,end=q.stdout.splitlines()
    assert re.fullmatch(fr'END {n} sets \d+ blocks \d+ colourings \d+ peak',end)
    print(end,flush=True)
    result=defaultdict(list)
    for row in extra:
        word,k,value=row.split()
        assert word=='SMALL' and 1<=int(k)<=n
        result[records[int(k)-1][0]].append(int(value))
    return result
def rows(name):
    with lzma.open(BASE/(name+'.xz'),'rt') as stream:
        for line in stream:yield json.loads(line)
def determined(n=5):
    binary=Path(f'scratch/outer{n}')
    p=subprocess.run([binary],text=True,capture_output=True,check=True)
    patterns=[[int(t) for t in q.split()] for q in p.stdout.splitlines()]
    print(p.stderr,end='',flush=True)
    records=[]
    for j,(flat,data) in enumerate(rows('fixed'+str(n))):
        assert flat==patterns[j] and len(flat)==n*3
        V=H+[tuple(flat[i:i+3]) for i in range(0,len(flat),3)]
        records.append((j,V,30,-1,data))
    assert len(records)==len(patterns) and patterns==sorted(patterns)
    assert not run(records)
    print('All',len(records),'determined patterns checked on',n,'additional rays.',flush=True)
def pair():
    def needed(z,A):
        B=[u for u in A if orth(z,u)]
        return len(B)>=3 and any(orth(i,j) for i,j in combinations(B,2))
    Q=set(X)-set(H)
    assert all(not needed(v,H) for v in Q)
    results=set()
    for v,w in combinations(Q,2):
        if orth(v,w) and needed(v,H+[w]) and needed(w,H+[v]):results.add(orbit((v,w)))
    assert results=={((1,-4,-2),(2,-1,3))}
    return list(results.pop())
def colourings(V):
    E,T=graph(V)
    def walk(chosen):
        t=next((a for a in T if chosen.isdisjoint(a)),None)
        if t is None:yield chosen;return
        for j in t:
            if all(not orth(V[i],V[j]) for i in chosen):yield from walk(chosen|{j})
    return list(walk(set()))
def checkbase(tag,C):
    V=[H[i] for i in range(49) if (C>>i)&1]
    assert len(V)==25 and tag==0 and V[0]==H[0]
    M=colourings(V)
    assert M and set.intersection(*M)=={0}
    Z=set(range(25))-set.union(*M)
    assert all(plane(V[i],V[j]) in H for i,j in combinations(Z,2) if orth(V[i],V[j]))
    count=0
    for a,b in combinations(combinations(range(1,25),2),2):
        if set(a)&set(b):continue
        count+=1
        assert any(not s.issuperset(a) and not s.issuperset(b) for s in M)
    print('First forced mark',C,'solutions',len(M),'fixed zeros',len(Z),'disjoint pair tests',count)
def forced():
    reps={H.index(orbit([v])[0]) for v in H}
    assert reps=={0,1,2,8,9,14}
    V=H+pair()
    todo={('omit',j) for j in reps}|{('twin',j) for j in range(49)}
    records=[]
    for (k,i),data in rows('forced'):
        todo.remove((k,i))
        records.append(((k,i),H if k=='omit' else V,25 if k=='omit' else 27,i,data))
    assert not todo
    small=run(records)
    a=[(i,m) for (k,i),r in small.items() if k=='omit' for m in r]
    assert a==[(0,62057566817821)]
    checkbase(*a[0])
    b=[(i,m) for (k,i),r in small.items() if k=='twin' for m in r]
    assert all(0<m<1<<49 and m.bit_count()>=25 for _,m in b)
    assert all(i==j or (M|N).bit_count()>27 for (i,M),(j,N) in combinations(b,2))
    print('Potential small blockers by marked ray with the extra pair',b)
    print('No two old marks forced through 27 rays with that extra pair.')
if __name__=='__main__':
    if '--fixed' not in sys.argv:forced()
    if '--forced' not in sys.argv:determined()
