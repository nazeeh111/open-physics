"""A solver-free audit of a single sparse SAT reduction and RUP proof."""
from math import comb
from itertools import combinations,permutations
from pathlib import Path
import gzip,sys
if not __debug__:raise SystemExit("Assertions required")
def contradiction(G):
    # Eliminate signs of scalar products and determinants over GF(2).
    n=len(G)
    def vol(x,y,z):
        a,b,c=sorted((x,y,z))
        return (1<<(1+comb(n,2)+comb(c,3)+comb(b,2)+a)) ^ ((x,y,z) in {(a,c,b),(b,a,c),(c,b,a)})
    rows={}
    for a in range(n):
        for b in G[a]:
            for c in G[b]-{a}:
                for d in G[c]-{a,b}:
                    u,v=sorted([a,d])
                    x=vol(a,b,c)^vol(b,c,d)^(1<<(1+comb(v,2)+u))
                    while x>1:
                        j=x.bit_length()
                        if j not in rows:rows[j]=x;break
                        x^=rows[j]
                    if x==1:return True
    return False
def encode(n,F,perms,forbidden,pos=1):
    # Reconstruction independent of CaDiCaL. Every edge in an arrangement
    # has a unique triad. Nonconstant variables enumerate possible added pairs.
    t=len(F)
    R=range(n);V=set(R)
    I=[{j for j,H in enumerate(F) if i in H} for i in R]
    assert all(I) and t<n<=26 and t>=11
    A=[set.union(*(set(F[j]) for j in I[i]))-{i} for i in R]
    f=list(map(len,I))
    assert all(len(A[i])==2*f[i] for i in R)
    assert all(len(A[i]&A[j])<=1 for i,j in combinations(R,2))
    load=[len(set.union(*(I[j] for j in row))) for row in A]
    F0={frozenset(B) for B in F}
    L=[[0]*n for _ in R]
    extra={}
    count=1
    for i,j in combinations(R,2):
        x=-1
        if j in A[i]:x=1
        elif (not A[i]&A[j] and all(A[k].isdisjoint(A[j]) for k in A[i])
              and load[i]+load[j]<=t-4 and load[i]+f[j]<=t-5 and load[j]+f[i]<=t-5):
            count+=1;x=count;extra[x]=(i,j)
        L[i][j]=L[j][i]=x
    clauses=[None,[1]]
    def edges(B):
        return [L[u][v] for u,v in zip(B,B[1:]+B[:1])]
    for i in R:
        for j in range(i):
            for k in range(j):
                for h in range(k):
                    for cycle in [(i,j,k,h),(i,j,h,k),(i,k,j,h)]:
                        E=edges(cycle)
                        if -1 not in E:clauses.append([-a for a in E if a!=1])
    for i in R:
        for j in range(i):
            for k in range(j):
                E=edges((i,j,k))
                if -1 not in E and max(E)>1:clauses.append([-a for a in E if a!=1])
    levels=[]
    for i in R:
        cap=t-5-load[i]
        if cap<0:clauses.append([]);cap=0
        old=[1]+[-1]*t
        candidates=[]
        for j,e in enumerate(L[i]):
            if e<=1:continue
            candidates.append(e)
            new=[1]
            for d in range(1,cap+2):
                known=old[d];need=old[max(0,d-f[j])]
                if need==-1:new.append(known)
                elif known==-1 and need==1:new.append(e)
                else:
                    count+=1;new.append(count)
                    if known!=-1:clauses.append([-known,count])
                    clauses.append(([-need] if need!=1 else [])+[-e,count])
            old=new
        if f[i]==1 or sum(f[q]>1 for q in A[i])<=1:clauses.append(candidates)
        clauses.append([-old[cap+1]]);levels.append(old)
    for e,(i,j) in extra.items():
        for a,x in enumerate(levels[i]):
            b=t-3+f[i]+f[j]-load[i]-load[j]-a
            if 0<=b<len(levels[j]) and x!=-1 and levels[j][b]!=-1:
                clauses.append([-x,-levels[j][b],-e])
    for i in R:
        for w in R:
            if f[w]<2 or w==i or w in A[i]:continue
            region=A[w]|{w}
            if region&A[i]:continue
            level=max(t-3-load[i]-f[w],0)
            if level<len(levels[i]):
                z=[-levels[i][level]]
                z+=[L[i][h] for h in sorted(region) if L[i][h]>0]
                z+=[L[w][h] for h in sorted(A[i]) if L[w][h]>0]
                clauses.append(z)
    for p in perms:
        assert len(p)==n and set(p)==V and {frozenset(p[i] for i in B) for B in F}==F0
        prefix=[]
        for e,(i,j) in extra.items():
            y=L[p[i]][p[j]];assert y>1
            if e==y:continue
            clauses.append(prefix+[e,-y]);count+=1
            clauses.extend([[-count,e]+prefix,[-count,-y]+prefix]);prefix=[count]
    def independent(selected):
        unhit=next((H for H in F if selected.isdisjoint(H)),None)
        if unhit is None:
            a=[L[i][j] for i,j in combinations(sorted(selected),2)]
            assert 1 not in a;clauses.append([q for q in a if q!=-1])
        else:
            for v in sorted(unhit):
                if A[v].isdisjoint(selected):independent(selected|{v})
    independent(set())
    for j,current in enumerate(forbidden,1):
        graph=[z.copy() for z in A]
        for e in current:
            i,k=extra[e];graph[i].add(k);graph[k].add(i)
        if not contradiction(graph):
            print('C',n,t,j,*(format(sum(1<<k for k in S),'x') for S in graph))
        clauses.append([-q for q in current])
    assert all(all(1<=abs(i)<=count for i in c) for c in clauses[1:])
    return clauses,count
def run(p,required=None):
    data=gzip.decompress(Path(p).read_bytes())
    src=iter(data)
    def num():
        val=bits=0
        while True:
            c=next(src);val|=(c&127)<<bits
            if c<128:return -(val>>1) if val%2 else val>>1
            bits+=7;assert bits<=35
    def many(n):
        assert 0<=n<1000000
        return [num() for _ in range(n)]
    n,t=num(),num()
    B=many(t)
    assert all(b>0 and b.bit_count()==3 and b<1<<n for b in B)
    if required is not None:assert (n,B)==required
    F=[{v for v in range(n) if b>>v&1} for b in B]
    P=[many(n) for _ in range(num())]
    forbidden=[many(num()) for _ in range(num())]
    F,count=encode(n,F,P,forbidden)
    assert num()==count and num()==len(F)-1
    steps=num()
    rules=[None]
    for i in range(steps):
        C=many(num())
        assert all(0<abs(x)<=count for x in C)
        yes={-x for x in C}
        assert not yes.intersection(C)
        clash=False
        refs=many(num())
        for ref in refs:
            assert 0<ref<len(rules) or 0<-ref<len(F)
            D=rules[ref] if ref>0 else F[-ref]
            possible={x for x in D if -x not in yes}
            if not possible:clash=True;break
            assert len(possible)==1,(i,ref,C,D,possible)
            yes.update(possible)
        assert clash,(i,C,refs)
        rules.append(C)
    assert steps and rules[-1]==[] and next(src,None) is None
    print(p,len(F)-1,'input clauses',len(P),'symmetries',len(forbidden),'blocks',steps,'checked RUP steps',file=sys.stderr)
if __name__=='__main__':
    for f in sys.argv[1:]:run(f)
