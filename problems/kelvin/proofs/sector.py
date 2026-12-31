"""Trace coordinates and all signed reflection sectors of the period-doubled problem.
All incidence computations use integer lifts. Positions in hundredths are labels only.
"""
from comparison import *
from collections import defaultdict
from itertools import permutations
from math import gcd
from functools import lru_cache
cells=((0,0,0),(100,100,100),(50,0,100),(150,0,100),(100,50,0),(100,150,0),(0,100,50),(0,100,150))
flips=list(product(range(2),repeat=3))
def tup(X):return tuple(map(tuple,X))
def rem(x):return tuple(j%200 for j in x)
def off(x):return tuple(j//200 for j in x)
def neg(x,g):return tuple(a*(-1)**s for a,s in zip(x,g))
def phase(q,s):return (-1)**(sum(a*b for a,b in zip(q,s))%2)
def shift(x,l):return tuple(a+200*b for a,b in zip(x,l))
def lift(x,o):
    v=tuple(b+(a-b+100)%200-100 for a,b in zip(x,o))
    assert max(abs(a-b) for a,b in zip(v,o))<100
    return v
def geometry(D):
    # Regenerate the three quadrilateral orbits and check every paired seam in the lift.
    a=(0,29,62);b=(39,)*3;c=(0,0,63);e=(0,50,100)
    proto=[([(62,0,29),c,b,a],(0,2)),([(50,50,50),e,b,a],(2,6)),([(0,0,100),e,c,a],(2,3))]
    P={}
    for i,(V,pair) in enumerate(proto):
        for v in permutations(range(3)):
            offs=0 if v in [(0,1,2),(1,2,0),(2,0,1)] else 100
            for k in flips:
                def move(x):return rem(tuple(j+offs for j in neg([x[t] for t in v],k)))
                tag=tuple(move(x) for x in V)
                ids=tuple(sorted(cells.index(move(cells[j])) for j in pair))
                if tag in P:assert (i,ids)==P[tag]
                P[tag]=(i,ids)
    assert len(P)==120 and P=={tup(x):(i,tuple(y)) for x,(i,y) in D['patches']}
    S={};edges=defaultdict(list);match={}
    for y,(f,(a,b)) in sorted(P.items()):
        H=[]
        for j,(x,t) in enumerate(combinations(y,2)):
            if j in [2,3]:continue
            rev=SEAM[f][len(H)].startswith('-')
            u,v=(t,x) if rev else (x,t)
            match[y,len(H)]=((u,v),rev)
            loc=off(lift(u,y[0]))
            assert lift(v,y[0])==shift(lift(v,u),loc)
            assert all(lift(cells[i],y[0])==shift(lift(cells[i],u),loc) for i in [a,b])
            edges[u,v].append((a,b))
            H.append(((u,v),rev,loc))
        S[y]=f,(a,b),H
    assert match=={(tup(k),j):(tup(q),r) for (k,j),(q,r) in D['oriented_links']}
    assert Counter(map(len,edges.values()))=={2:72,3:112}
    types={}
    for u,R in edges.items():
        z=sorted(set(R))
        if len(R)==2:assert len(z)==1
        else:assert z==list(combinations(sorted(set(sum(z,()))),2)) and len(z)==3
        types[u]=z
    return S,types
def inner_labels(rows):
    t=sorted({v for tags,*_ in rows[0] for v in tags if outer(v) is None})
    for f in rows:assert set(t)=={v for tags,*_ in f for v in tags if outer(v) is None}
    assert len(t)==1160
    return {v:80+i for i,v in enumerate(t)}
def dof(tag,J):
    t=outer(tag)
    if t is not None:return t[0]*20+t[1]
    return J[tag]
def entries(rows,lam):
    # The last row/column carries the difference of the pressure test variables.
    J=inner_labels(rows)
    for f in rows:
        M=defaultdict(Q)
        for tags,H,m,i in f:
            ix=[dof(v,J) for v in tags]
            for k,a in enumerate(ix):
                M[a,1240]+=i
                for j,b in enumerate(ix):
                    if a<=b:M[a,b]+=H[k][j]-lam*m*(j==k)
        yield M
def reflection(S,E,q,chi):
    # Each side has either one trace or three traces satisfying x01-x02+x12=0.
    # Project the one- or two-dimensional basis by character averaging.
    # Coordinates consist of a list (block number, integer factor) per pair.
    basis=defaultdict(list);count=0
    for u in sorted(E):
        orbit={g:tuple(rem(neg(x,g)) for x in u) for g in flips}
        if min(orbit.values())!=u:continue
        select=[]
        for vec in ([(1,)] if len(E[u])==1 else [(1,1,0),(0,1,1)]):
            values=defaultdict(int)
            for g,y in orbit.items():
                def image(j):return cells.index(rem(neg(cells[j],g)))
                gain=phase(chi,g)*phase(q,off(neg(u[0],g)))
                for (a,b),z in zip(E[u],vec):
                    c,d=image(a),image(b)
                    lab=tuple(sorted((c,d)))
                    assert lab in E[y]
                    values[y,lab]+=z*gain*(1 if c<d else -1)
            s=[values[u,p] for p in E[u]];l=gcd(*s)
            if not l:assert not any(values.values());continue
            if select and all(select[0][j]*s[i]==select[0][i]*s[j] for i,j in combinations(range(3),2)):continue
            select.append(s)
            for (y,lab),v in values.items():
                assert v%l==0
                if v:basis[y,lab].append((count,v//l))
            count+=1
    for y,U in E.items():
        if len(U)==3:
            sums=Counter()
            for j,t in enumerate(U):
                for b,v in basis[y,t]:sums[b]+=v*(-1)**j
            assert all(x==0 for x in sums.values())
    press={};size=[]
    for i,x in enumerate(cells):
        orbit={g:cells.index(rem(neg(x,g))) for g in flips}
        if min(orbit.values())!=i:continue
        vals=Counter()
        for g,j in orbit.items():
            vals[j]+=phase(chi,g)*phase(q,off(neg(x,g)))
        a=vals[i]
        if a:
            for j,v in vals.items():
                assert abs(v)==a
                press[j]=len(size),v//a
            size.append(len(vals))
        else:assert all(v==0 for v in vals.values())
    proj=[]
    for y,(f,pair,H) in S.items():
        P=[]
        for side,rev,loc in H:
            P.append(tuple((j,v*phase(q,loc),rev) for j,v in basis[side,pair]))
        U=Counter()
        for i,k in enumerate(pair):
            if k in press:
                j,v=press[k]
                U[j]+=v*phase(q,off(lift(cells[k],y[0])))*(-1)**i
        proj.append((f,tuple(P),tuple((j,v) for j,v in sorted(U.items()) if v)))
    return count,size,proj
def volumes(S,stats):
    # Unnormalized phase-twisted chamber vector. Opposite incidences cost at most a factor 2.
    G=[]
    for j in range(8):
        G.append(tuple(sum(stats[f][i] for f,p,H in S.values() if j in p) for i in range(3)))
    return 2*max(x[1] for x in G),2*max(x[2] for x in G)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    D=src();rows,V=reconstruct(D);S,E=geometry(D)
    print('Gamma / D upper',list(map(float,volumes(S,V))))
    for q in [(0,0,0),(1,0,0),(1,1,0),(1,1,1)]:
        dims=[reflection(S,E,q,chi)[:2] for chi in flips]
        assert sum(n for n,t in dims)==296 and sum(len(t) for n,t in dims)==8
        print(q,'trace blocks / pressures',[(n,len(t)) for n,t in dims])
