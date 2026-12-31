"""Dual vertex links. Main routine asks which marked links admit a compatible one-ring."""
from itertools import combinations,product
from functools import lru_cache
from collections import Counter,defaultdict

def pair(a,b):return (a,b) if a<b else (b,a)
class Link:
    def __init__(self,N):
        self.n=N;self.b=N-2
        self.ne=[set() for _ in range(N)]
        for k in range(self.b):
            for j in [(k+1)%self.b,(k+2)%self.b,self.b+k%2]:
                self.ne[k].add(j);self.ne[j].add(k)
        self.o=sorted((u,v) for u in range(N) for v in self.ne[u] if u<v)
        assert len(self.o)==3*(N-2)
        self.ax={k for k in range(N) if len(self.ne[k])==6}
        self.tr=[t for t in combinations(range(N),3) if all(b in self.ne[a] for a,b in combinations(t,2))]
        self.grp=list(self.auto())
        assert len(self.grp)==(24 if N==14 else 120)
        self.states=[]
        for n in ([0,2,4] if N==14 else [0]):
            for u in combinations(range(self.b),n):
                if any(b in self.ne[a] for a,b in combinations(u,2)):continue
                for m in self.match(set(range(N))-self.ax-set(u)):
                    self.states.append((frozenset(u),frozenset(m)))
        def image(g,u,m):
            return frozenset(g[x] for x in u),frozenset(pair(g[x],g[y]) for x,y in m)
        self.owner={};self.rep=[]
        for i,s in enumerate(self.states):
            if s not in self.owner:
                self.rep.append(i)
                for g in self.grp:self.owner[image(g,*s)]=i
        assert len(self.owner)==len(self.states)
    def match(self,V):
        if not V:yield ();return
        i=min(V)
        for j in sorted(self.ne[i]&V):
            for m in self.match(V-{i,j}):yield ((i,j),*m)
    def auto(self):
        def recur(p,R):
            if not R:yield tuple(p[i] for i in range(self.n));return
            v=max(R,key=lambda j:len(self.ne[j]&p.keys()))
            for u in set(range(self.n))-set(p.values()):
                if len(self.ne[u])==len(self.ne[v]) and all((k in self.ne[v])==(a in self.ne[u]) for k,a in p.items()):
                    yield from recur({**p,v:u},R-{v})
        yield from recur({},set(range(self.n)))
    def cyc(self,v,start=None,next_=None):
        y=self.ne[v]
        a=min(y) if start is None else start
        b=min(self.ne[a]&y) if next_ is None else next_
        out=[a,b]
        for k in range(len(y)-2):
            out.append(next(iter((self.ne[out[-1]]&y)-{out[-2]})))
        assert set(out)==y
        return tuple(out)
    def deg(self,s,i):
        return 12 if i in s[0] else 14
    def sig(self,s,v,c,swap=False):
        d,m=s
        return tuple((j in d, *(((pair(v,j) in m),(j in self.ax)) if swap else ((j in self.ax),(pair(v,j) in m))), pair(j,l) in m) for j,l in zip(c,c[1:]+c[:1]))
    def name(self,i):
        s=self.states[i]
        return (self.n,self.owner[s])
links={N:Link(N) for N in [12,14]}
@lru_cache(None)
def frames(n,d):
    H=links[n]
    seen=set();Q=defaultdict(list)
    for k in range(n):
        if len(H.ne[k])!=d:continue
        for a in H.ne[k]:
            for b in H.ne[k]&H.ne[a]:
                if (k,a,b) in seen:continue
                seen.update((g[k],g[a],g[b]) for g in H.grp)
                c=H.cyc(k,a,b)
                for s in H.states:
                    Q[H.deg(s,k),H.sig(s,k,c,True)].append((s,k,c))
    return Q
def shell(n,i):
    G=links[n];s=G.states[i]
    ans=[]
    for v in range(n):
        H=links[G.deg(s,v)]
        c=G.cyc(v)
        raw=frames(H.n,len(c))[G.n,G.sig(s,v,c)]
        outcomes=set()
        for u,k,t in raw:
            w={x:y for x,y in zip(c,t)}
            signatures={}
            for j in c:
                b=min(G.ne[v]&G.ne[j])
                signatures[j]=H.sig(u,w[j],H.cyc(w[j],k,w[b]),v>j)
            outcomes.add(((H.n,H.owner[u]),tuple(sorted(signatures.items()))))
        ans.append([(k,dict(t)) for k,t in sorted(outcomes)])
    return ans
def prune(n,D):
    G=links[n]
    changed=True
    while changed:
        changed=False
        for i,j in G.o:
            for u,v in [(i,j),(j,i)]:
                if not D[v]:return False
                allowed={w[u] for k,w in D[v]}
                d=[(k,t) for k,t in D[u] if t[v] in allowed]
                if not d:return False
                if len(D[u])>len(d):D[u]=d;changed=True
    return True
def solutions(n,D):
    if not prune(n,D):return
    rem=[j for j,r in enumerate(D) if len(r)>1]
    if not rem:yield D;return
    j=min(rem,key=lambda j:len(D[j]))
    for r in D[j]:
        A=D.copy();A[j]=[r]
        yield from solutions(n,A)
def solve():
    U={(n,i):shell(n,i) for n,G in links.items() for i in G.rep}
    assert len(U)==30 and [len(g.states) for g in links.values()]==[125,354]
    while True:
        W={}
        for key,D in U.items():
            n,i=key
            E=[[r for r in row if r[0] in U] for row in D]
            if prune(n,E) and next(solutions(n,E.copy()),None):W[key]=E

        if W.keys()==U.keys():break
        U=W
    return W
