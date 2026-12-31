"""Collapse two possible row origins. Use the first simulation in each binary class."""
from quotient import necklace
from pathlib import Path
from collections import Counter
import itertools as it,json,numpy as np
def group():
    rows=list(map(json.loads,Path('results/stacks.jsonl').read_text().splitlines()))[1:]
    groups={}
    for r in rows:
        s=necklace(r['word'])
        net=2*len(r['word'])//len(s);m=len(r['word'])
        t=s.count('1')*net;z=sum(a==b=='1' for a,b in zip(s,s[1:]+s[:1]))*net
        expected=dict(zip(['12','14','15','16'],[2*m+t,6*m-4*t+z,2*(t-z),z]))
        assert {k:v for k,v in expected.items() if v}==r['cells'],(r['word'],s,expected,r['cells'])
        assert r['N']==(4*len(s)-s.count('1'))*net
        groups.setdefault(s,[]).append(r)
    return groups
def count(s,k):
    return Counter(min(w,w[::-1]) for i in range(len(s)) if (w:=(s*k)[i:i+k]))
def words(k):
    return [''.join(v) for v in it.product('01',repeat=k)]
def fit(data,k):
    keys=sorted({min(u,u[::-1]) for u in words(k)}-{'0'*k})
    X=np.array([[count(s,k)[u] for u in keys] for s in data])
    n=np.array([4*len(s)-s.count('1') for s in data])
    v=np.array([z[0]['p2']['cost']-data['0'][0]['p2']['cost'] for z in data.values()])*n
    learn=np.array([z[0]['set']=='train' for z in data.values()])
    a,_,rank,_=np.linalg.lstsq(X[learn],v[learn],rcond=1e-9)
    R=(X@a-v)/n
    def err(u):return [float((u@u/len(u))**.5),float(max(abs(u)))]
    mu=err(R[learn]);t=err(R[~learn])
    print('k,rank',k,rank,'train',*mu,'test',*t)
    scale=10**9;a=np.rint(scale*a).astype(int)
    cost=dict(zip(keys,map(int,a)));cost['0'*k]=0
    def find(value):
        p={u:0 for u in words(k-1)}
        for _ in p:
            ok=True
            for w in words(k):
                x,y=w[:-1],w[1:]
                val=p[x]+cost[min(w,w[::-1])]-value*int(w[0])
                if val<p[y]:p[y]=val;ok=False
            if ok:return p
    l=-scale;h=scale
    while l+1<h:
        m=(l+h)//2
        if find(m):l=m
        else:h=m
    print('floor',l,'min edge',min(cost.values()))
    if k==5:
        assert l>0
        Path('proofs/binary.json').write_text(json.dumps(dict(scale=scale,cost=cost,rate=l,p=find(l)),indent=2,sort_keys=True)+'\n')
    return dict(k=k,rank=int(rank),train=mu,test=t,bound=l,weights=cost)
if __name__=='__main__':
    T=group();print(len(T),'first',sum(t[0]['set']=='train' for t in T.values()))
    print('reused patterns',[[x['word'] for x in r] for r in T.values() if len(set(x['set'] for x in r))>1])
    Path('results/binary.json').write_text(json.dumps([fit(T,k) for k in range(1,9)],indent=2)+'\n')
