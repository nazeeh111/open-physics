"""Rebuild the finite problem independently and verify every RUP step. No SAT solver."""
import itertools as it,lzma,sys
from pathlib import Path
if not __debug__:raise SystemExit('Use Python without -O')
def graph():
    # 0 denotes a zero coordinate. Otherwise sign * (1+log label).
    rows=[]
    for w in it.product(range(-5,6),repeat=3):
        nonzero=[x for x in w if x]
        if nonzero and nonzero[0]==1:rows.append(w)
    rows.sort(key=lambda w:(3-w.count(0),tuple(i for i,x in enumerate(w) if x),
                            tuple(x<0 for x in w if x),tuple(abs(x) for x in w if x)))
    def adj(v,w):
        # Encode each nonzero product by +/- (1+sum of labels).
        z=[(1+(abs(a)+abs(b)-2)%5)*(1 if a*b>0 else -1) for a,b in zip(v,w) if a*b]
        if len(z)<3:return not sum(z)
        two=[p for p in z if z.count(p)==2]
        if not two:return False
        other=sum(z)-2*two[0]
        return other*two[0]<0 and (abs(other)-abs(two[0]))%5==1
    allE={(u,v) for u,v in it.combinations(rows,2) if adj(u,v)}
    allT=[(u,v,w) for u,v,w in it.combinations(rows,3) if (u,v) in allE and (u,w) in allE and (v,w) in allE]
    active=set(it.chain.from_iterable(allT))
    W=[w for w in rows if w in active]
    num={w:j+1 for j,w in enumerate(W)}
    E=sorted((num[a],num[b]) for a,b in allE if a in active and b in active)
    T=[tuple(num[a] for a in t) for t in allT]
    assert (len(rows),len(W),len(E),len(T))==(133,85,246,50)
    return W,E,T
def cnf(n,E,T,covers,cap=30):
    # Variables 1..n are the chosen vertices. Then one variable per triple or edge.
    F=[]
    for h,relation in enumerate(T+E,n+1):
        for v in relation:F.append([-h,v])
    for v in range(1,n+1):
        F.append([j for j,t in enumerate(T,n+1) if v in t]+[-v])
        ns=sorted(b if a==v else a for a,b in E if v==a or v==b)
        if len(ns)<3:F.append([-v])
        else:
            for pair in it.combinations(ns,2):F.append([-v]+[k for k in ns if k not in pair])
    # cnt[i,j] must hold whenever the first i vertices include >= j selected ones.
    cnt={}
    k=n+len(T)+len(E)
    for i in range(1,n+1):
        for j in range(1,1+min(cap,i)):
            k+=1;cnt[i,j]=k
            F.append([-i,k] if j==1 else [-i,-cnt[i-1,j-1],k])
            if i>j:F.append([-cnt[i-1,j],k])
        if i>cap:F.append([-cnt[i-1,cap],-i])
    for s in covers:
        assert len(s)==n and set(s)<=set('0123')
        ones={i for i,c in enumerate(s,1) if c in '13'}
        assert all(a not in ones or b not in ones for a,b in E)
        holes=[j for j,t in enumerate(T,n+1) if ones.isdisjoint(t)]
        outside=[i for i,c in enumerate(s,1) if c in '01']
        assert all(not set(outside).isdisjoint(T[j-n-1]) for j in holes)
        # Every uncolourable subset meets outside and contains a missed triple.
        F.extend([outside,holes])
    return k,F
def verify(k,F,proof):
    clauses=dict(enumerate(F,1));steps=0;last=len(F)
    for line in proof:
        row=list(map(int,line.split()))
        j=row[0];end=row.index(0)
        assert j>last and row[-1]==0 and end>=1 and not 0 in row[end+1:-1]
        C=row[1:end];last=j
        assert all(1<=abs(x)<=k for x in C)
        true={-v for v in C}
        assert all(v not in true for v in C)
        conflict=False
        for h in row[end+1:-1]:
            D=clauses[h]
            # Unit propagation under the negation of C.
            available={x for x in D if -x not in true}
            if not available:
                conflict=True;break
            assert len(available)==1,(j,h,len(available))
            true.update(available)
        assert conflict,('not RUP',j)
        clauses[j]=C;steps+=1
    assert steps>0 and clauses[last]==[]
    return steps
def main():
    root=Path('cert/mod5')
    L=(root/'covers.txt').read_text().splitlines()
    V,E,T=graph()
    k,F=cnf(len(V),E,T,L)
    print('active vertices',len(V),'edges',len(E),'triangles',len(T),'covers',len(L),'variables',k,'clauses',len(F),flush=True)
    if '--compare' in sys.argv:
        lines=Path('scratch/h5.cnf').read_text().splitlines()
        assert lines[0]==f'p cnf {k} {len(F)}'
        assert [list(map(int,row.split())) for row in lines[1:]]==[c+[0] for c in F]
    with lzma.open(root/'proof.rup.xz','rb') as f:count=verify(k,F,f)
    print('verified',count,'RUP steps to the empty clause. No uncolourable subset on at most 30 vertices.')
if __name__=='__main__':main()
