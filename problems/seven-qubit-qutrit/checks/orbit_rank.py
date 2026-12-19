"""Linear rank tests in cyclotomic reductions, using only the standard library."""
from permgroup import A5,a,b,six,cosets,powers,mul,inv,fano,require
from itertools import product,combinations

p=421
require(all(p%j for j in range(2,21)),'prime modulus')


def root(n):
    return next(w for w in range(2,p) if pow(w,n,p)==1 and
                all(pow(w,j,p)!=1 for j in range(1,n)))


def action(perm,local,order):
    # D(g) sends |x> to phase[x] |to[x]>.
    # The pair (k,b) represents diag(z,z^-1)^k X^b.
    d=len(perm);z=root(order);n=1<<d
    require(tuple(sorted(perm))==tuple(range(d)),'qubit permutation')
    to=[];phase=[]
    for x in range(n):
        i=t=0
        for j,(k,b) in enumerate(local):
            u=((x>>j)&1)^b
            i+=u<<perm[j]
            t+=k*(1-2*u)
        to.append(i);phase.append(pow(z,t%order,p))
    return tuple(to),tuple(phase)


def six_matrices(j):
    dec={mul(g,h):(j*i,l) for l,h in enumerate([A5[0],b]) for i,g in enumerate(powers(a))}
    return {g:action(six[g],[dec[h] for i,h in cosets[g]],5) for g in A5}


def seven_matrices(mode):
    lines=[v for v in combinations(range(7),3) if (v[0]+1) ^ (v[1]+1) ^ (v[2]+1)==0]
    pencil=[[v for v in lines if i in v] for i in range(7)]
    def coordinate(g,i):
        h=[pencil[g[i]].index(tuple(sorted(g[k] for k in t))) for t in pencil[i]]
        return (h[0] if mode==2 else 0, int((h[1]-h[0])%3==2))
    return {g:action(g,[coordinate(g,i) for i in range(7)],3) for g in fano()}


def generators(G):
    t=tuple(range(len(G[0])));pool=[t];seen={t};out=[]
    for y in G:
        if y in seen:continue
        out.append(y)
        for x in pool:
            for h in out:
                q=mul(x,h)
                if q not in seen:
                    seen.add(q);pool.append(q)
    require(seen==set(G),'closure')
    return out


def check_action(U):
    G=list(U)
    for g in generators(G):
        u,c=U[g]
        for h in G:
            v,d=U[h]
            x,y=U[mul(g,h)]
            require(all(u[k]==x[i] and c[k]*d[i]%p==y[i] for i,k in enumerate(v)),
                    'representation property')


def character(G,n,choice):
    ell=5 if n==6 else 7
    g=a if ell==5 else next(g for g in G if len(powers(g))==7)
    h={mul(mul(x,g),inv(x)) for x in G}
    require(len(h)==(12 if ell==5 else 24),'class size')
    z=root(ell)
    def tr(t):
        j=len(powers(t))
        if j!=ell:return {1:3,2:-1,3:0,4:1}[j]
        l=choice if t in h else 3-choice
        exps=([0,l,-l] if n==6 else ([1,2,4] if l==1 else [3,5,6]))
        return sum(pow(z,v%ell,p) for v in exps)%p
    return {x:tr(x) for x in G}


def project(U,chi,c):
    n=len(U[c][0]);P=[[0]*n for _ in range(n)]
    for g,(u,v) in U.items():
        h=chi[inv(g)]
        for x,y in enumerate(u):P[y][x]+=h*v[x]
    A=[[0]*n for _ in range(n)]
    for h in powers(c):
        u,v=U[h]
        for i in range(n):
            for j,k in enumerate(u):A[i][j]+=P[i][k]*v[j]
    q=pow(len(U),-1,p)
    return [[x*q%p for x in row] for row in A]


def pivots(cols):
    basis={};indices=[]
    for j,col in enumerate(cols):
        v=list(col)
        for u,h in basis.items():
            z=v[u]
            if z:v=[(s-z*t)%p for s,t in zip(v,h)]
        w=next((u for u,r in enumerate(v) if r),None)
        if w is None:continue
        z=pow(v[w],-1,p)
        basis[w]=tuple(x*z%p for x in v)
        indices.append(j)
    return indices


def witness(U,ch,n):
    G=list(U);c=next(g for g in G if len(powers(g))==3)
    P=project(U,ch,c);N=1<<n
    m=sum(P[i][i] for i in range(N))%p
    rows=pivots(P);cols=pivots(zip(*P))
    require(m in (2,4) and len(rows)==len(cols)==m,'multiplicity')
    def entry(g,h):
        q=mul(inv(g),h)
        return sum(ch[mul(u,q)] for u in powers(c))*pow(3,-1,p)%p
    ids=G[0]
    H=next([ids,x,y] for x,y in combinations(G[1:],2)
           if len(pivots([[entry(g,h) for g in (ids,x,y)] for h in (ids,x,y)]))==3)
    L={};R={}
    for g in H:
        u,d=U[g]
        v,f=U[inv(g)]
        L[g]=[[P[i][k]*f[j]%p for j,k in enumerate(v)] for i in rows]
        R[g]=[[P[k][i]*pow(f[j],-1,p)%p for j,k in enumerate(v)] for i in cols]
        require(all(u[v[x]]==x and f[x]*d[v[x]]%p==1 for x in range(N)),'inverse')
    def matrices():
        for x,z in product(range(N),repeat=2):
            if not 1<=(x|z).bit_count()<=2:continue
            sign=[1-2*((k&z).bit_count()%2) for k in range(N)]
            def block(g,h):
                A=[[sign[i]*lrow[i^x] for i in range(N)] for lrow in L[g]]
                return [sum(u*v for u,v in zip(r,s))%p for r in A for s in R[h]]
            base=block(ids,ids)
            for g,h in product(H,repeat=2):
                if g==h:continue
                alpha=entry(g,h)
                yield [(v-alpha*u)%p for u,v in zip(base,block(g,h))]
            for g in H[1:]:
                yield [(v-u)%p for u,v in zip(base,block(g,g))]
    C=pivots(matrices())
    require(len(C)==m*m,('compression span',m,C))
    return m,C


def run():
    for n in (6,7):
        for j in (1,2):
            U=six_matrices(j) if n==6 else seven_matrices(j)
            check_action(U)
            for h in (1,2):
                m,C=witness(U,character(list(U),n,h),n)
                require(m==(4 if n==6 and j==h else 2),'character multiplicity')
                print('rank test',n,j,h,'multiplicity',m,'pivots',C,flush=True)


if __name__=='__main__':run()
