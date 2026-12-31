"""Verify the marked-link enumeration and flag transitions. Uses no manifold library."""
from links import *
from itertools import permutations
from pathlib import Path
import json
def category(key):
    n,i=key;G=links[n];u,m=G.states[i]
    if n==12:
        L=sorted(sum(a in N and b in N for a,b in m) for N in G.ne)
        assert L==[1]*12
        a=sum({pair(g[x],g[y]) for x,y in m}==m for g in G.grp)
        return {6:'A',24:'J'}[a]
    if len(u)==4:
        assert all(x%2==y%2 for x,y in m)
        return 'W'
    if len(u)==2:
        x,y=sorted(u);d=min(y-x,12+x-y)
        return {3:'B',5:'C'}[d]
    return {0:'P',2:'Q',4:'R'}[sum(a%2==b%2 for a,b in m)]
def classify():
    U=solve();rename={k:category(k) for k in U}
    assert len(U)==8 and set(rename.values())==set('JWPQRABC')
    charts={};counts=Counter()
    for key,D in U.items():
        n,i=key;G=links[n];S=G.states[i];z=rename[key]
        for labels in solutions(n,D.copy()):
            T=tuple(rename[r[0][0]] for r in labels)
            counts[z]+=1
            assert len(T)==n
            if z=='P':
                assert T[-2:]==('P','P')
                if set(T)<=set('PQ'):continue
                assert Counter(T)==Counter('PP'+'BC'*6)
            if z in 'QR':
                assert set(T)<=set('PQR')
                continue
            assert Counter(T)==Counter(dict(A='BC'*6,B='AAPP'+'B'*4+'C'*6,
                C='AAPP'+'B'*6+'C'*4,P='PP'+'BC'*6,J='W'*12,W='J'*4+'W'*10)[z])
            if z in charts:
                u=charts[z][2]
                assert any({pair(g[a],g[b]) for a,b in S[1]}==S[1]
                      and all(u[g[j]]==T[j] for j in range(n)) for g in G.grp)
            charts[z]=(G,S,T)
    assert len(charts)==6
    print('Surviving marked links and complete local assignments',dict(sorted(counts.items())))
    return charts

def flags(D):
    sym={z:[g for g in G.grp if {pair(g[x],g[y]) for x,y in s[1]}==s[1] and all(t[g[x]]==t[x] for x in range(G.n))] for z,(G,s,t) in D.items()}
    def sig(z,i,c,flip=False):
        G,s,t=D[z]
        return tuple((t[j],q) for j,q in zip(c,G.sig(s,i,c,flip)))
    def flag(x,i,j,k):
        return (x,*min((g[i],g[j],g[k]) for g in sym[x]))
    fs=sorted({flag(x,*t) for x,(G,*_) in D.items() for r in G.tr for t in permutations(r)})
    idx={s:i for i,s in enumerate(fs)}
    S=[];ds=[]
    for x,i,j,k in fs:
        G,s,t=D[x];y=t[i];H,u,v=D[y]
        a=G.cyc(i,j,k)
        out=set()
        for I,q in enumerate(v):
            if q==x and len(H.ne[I])==len(a):
                for J in H.ne[I]:
                    for K in H.ne[I]&H.ne[J]:
                        if sig(x,i,a)==sig(y,I,H.cyc(I,J,K),True):out.add(flag(y,I,J,K))
        opp=(G.ne[i]&G.ne[j])-{k}
        assert len(opp)==1
        r=next(iter(opp))
        S.append([set(idx[w] for w in out),idx[flag(x,j,i,k)],idx[flag(x,i,k,j)],idx[flag(x,i,j,r)]])
        ds.append(len(a))
    print('Flags',len(S),'initial multiplicities for crossing',dict(Counter(len(y[0]) for y in S)))
    def go(u,w):
        X={u}
        for k in w:
            X=({S[v][k] for v in X} if k else set().union(*(S[v][0] for v in X)))
        return X
    while True:
        change=0
        for i,q in enumerate(S):
            z=q[0].copy()
            for j in q[0]:
                if i not in S[j][0] or any(S[j][k] not in S[q[k]][0] for k in [2,3]) or i not in go(j,[1,0,1,0,1]):
                    z.remove(j);change+=1
            q[0]=z
        if not change:break
    assert all(len(y[0])==1 for y in S)
    T=[[next(iter(y[0])),*y[1:]] for y in S]
    verify(T,ds)
    return T,ds,fs
def cycles(T,D,i):
    for j in range(4):
        yield [j,j]
        for k in range(j):
            yield [j,k]*(2 if j-k>1 else (3 if k!=2 else D[i]))
def verify(T,D):
    seen={0}
    while True:
        new=seen|{t for x in seen for t in T[x]}
        if seen==new:break
        seen=new
    assert len(seen)==len(T)
    for i in range(len(T)):
        for w in cycles(T,D,i):
            x=i
            for j in w:x=T[x][j]
            assert i==x
def det(T):a,b,c,d=T;return a*d-b*c
def vec(P,x):
    a,b,c,d=P;u,v=x
    return a*u+b*v,c*u+d*v
def mult(a,b):
    U,x,s=a;V,y,t=b
    p,q,r,h=V;z,w=vec(U,y);f,g=x
    a,c=vec(U,(p,r));b,d=vec(U,(q,h))
    return ((a,b,c,d),(f+z,g+w),s+det(U)*t+f*w-g*z)
I=((1,0,0,1),(0,0),0)
def read_label(z):
    assert len(z)==7 and all(type(a)==int for a in z)
    assert abs(det(z[:4]))==1
    return tuple(z[:4]),tuple(z[4:6]),z[6]
def nil_check(T,D,name):
    raw=json.loads(Path(__file__).with_name('walks.json').read_text())[name]
    assert len(raw)==len(T) and all(len(a)==4 for a in raw)
    W=[[read_label(g) for g in r] for r in raw]
    for i in range(len(T)):
        for w in cycles(T,D,i):
            x=i;g=I
            for j in w:
                g=mult(g,W[x][j]);x=T[x][j]
            assert g==I and x==i
    # Every state can be reached and left at unit group cost.
    seen={0}
    while True:
        new=seen|{T[x][j] for x in seen for j in range(4) if W[x][j]==I}
        if seen==new:break
        seen=new
    assert len(seen)==len(T)
    # Therefore every single transition label is the value of a closed walk at 0.
    U=sorted(set(a for row in W for a in row));B={I}
    for n in range(6):
        B.update([mult(x,y) for x in B for y in U])
        V=[a for a in sorted(B) if a[0]==I[0] and a[1]!=I[1]]
        for a,b in combinations(V,2):
            z=mult(a,b)[2]-mult(b,a)[2]
            if z:
                print('Checked all relators, closed-walk translations',a[1:],b[1:],'central commutator',z)
                return
    raise AssertionError('missing independent translations')
def systems():
    D=classify()
    yield 'mixed',{z:D[z] for z in 'ABCP'}
    G,s,t=D['P']
    yield 'cross',{'P':(G,s,('P',)*14)}
    yield 'standard',{z:D[z] for z in 'JW'}
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    for name,Z in systems():
        print(name,flush=True)
        T,D,F=flags(Z)
        if name!='standard':nil_check(T,D,name)

def reference():
    from exact import diagram,sites,O,dot,sub
    # Match each power-cell link to its abstract prototype by incidence, without using lengths.
    for i in [0,2]:
        S=sites(i);L=links[len(S)-1]
        T,cycles=diagram(i)
        H=[set() for _ in range(L.n)]
        for t in T:
            for j,k in combinations(t,2):
                H[j-1].add(k-1);H[k-1].add(j-1)
        def match(P,left):
            if not left:return P
            u=max(left,key=lambda j:len(H[j]&P.keys()))
            for v in set(range(L.n))-set(P.values()):
                if len(H[u])==len(L.ne[v]) and all((s in H[u])==(t in L.ne[v]) for s,t in P.items()):
                    Y=match({**P,u:v},left-{u})
                    if Y:return Y
        phi=match({},set(range(L.n)))
        assert phi and {tuple(sorted(phi[j-1] for j in t)) for t in T}==set(L.tr)
        U=frozenset(phi[j] for j in H_indices(L) if S[j+1][0]<2)
        assert not i==0 or not U
        M=frozenset(pair(phi[j],phi[k]) for j in H_indices(L) for k in H[j]
                    if dot(sub(S[j+1][1],S[k+1][1]),sub(S[j+1][1],S[k+1][1]))==4)
        tag=category((L.n,L.owner[U,M]))
        assert tag==('J' if i==0 else 'W')
        # A nearest pair with doubled squared distance 4 is exactly a sixfold edge.
        assert all((len(t)==6)==(dot(s[1],s[1])==4) for t,s in zip(cycles,S[1:]))
        print('Power diagram reference',i,tag)
def H_indices(L):return range(L.n)
if __name__=='__main__':reference()
