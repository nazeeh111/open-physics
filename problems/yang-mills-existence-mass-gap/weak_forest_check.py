#!/usr/bin/env python3
"""Independent, exact modular determinant checks for weak-thermal.tex.

Finite-field computations are controls, not proofs of real identities.
The calculation forms the quadratic form in the original forest coordinates.
"""
from itertools import product, combinations
from math import prod

P = 1201
generator = next(g for g in range(2,P) if
                 all(pow(g,(P-1)//q,P)!=1 for q in (2,3,5)))


def zero(n):
    return [[0]*n for _ in range(n)]


def diagonalize(matrix, inverse=False):
    n=len(matrix)
    a=[r.copy() for r in matrix]
    if inverse:
        for i,row in enumerate(a):
            row.extend(int(i==j) for j in range(n))
    det=1
    for j in range(n):
        k=next((k for k in range(j,n) if a[k][j]%P),None)
        if k is None:
            assert not inverse
            return 0
        if k!=j:
            a[j],a[k]=a[k],a[j]
            det=-det
        pivot=a[j][j]%P
        det=det*pivot%P
        s=pow(pivot,-1,P)
        a[j]=[(x*s)%P for x in a[j]]
        for k in (range(n) if inverse else range(j+1,n)):
            t=a[k][j]%P
            if k==j or not t:
                continue
            a[k][j:]=[(x-t*y)%P for x,y in zip(a[k][j:],a[j][j:])]
    return [r[n:] for r in a] if inverse else det


def outer(a,row,c=1):
    for i,x in row:
        for j,y in row:
            a[i][j]=(a[i][j]+c*x*y)%P


def oscillator(j,n):
    assert (P-1)%n==0
    z=pow(generator,(P-1)//n*j,P)
    return (2-z-pow(z,-1,P))%P


def check(sides,m,torus,many_roots):
    # Temporal spacing 3/5, transverse regularization H^{-8}.
    alpha=3*pow(5,-1,P)%P
    shift=pow(137,-8,P) if torus else 0
    box=list(product(*(range(n) for n in sides)))
    label={v:i for i,v in enumerate(box)}
    def step(v,j):
        w=list(v)
        w[j]=(w[j]+1)%sides[j]
        return tuple(w)
    link=[(v,j) for v in box for j in range(3) if torus or v[j]+1<sides[j]]
    edge={key:i for i,key in enumerate(link)}
    ends=[(label[v],label[step(v,j)]) for v,j in link]
    N,E=len(box),len(link)
    # Reverse the usual coordinate order of the rooted tree.
    fixed=set()
    roots=set()
    for v in box:
        local=tuple(x%2 for x in v) if many_roots else v
        if not any(local):
            roots.add(label[v])
            continue
        axis=next(i for i in range(3) if local[i])
        u=list(v)
        u[axis]-=1
        fixed.add(edge[tuple(u),axis])
    assert len(fixed)+len(roots)==N and 0 in roots

    def anchored(t,e):
        return (t==0 or not torus) and e in fixed
    X={(t,e):None for t in range(m) for e in range(E) if not anchored(t,e)}
    X={x:i for i,x in enumerate(X)}
    g={(t,i):None for t in range(m) if t==m-1 or not torus for i in range(1,N)}
    g={x:i+len(X) for i,x in enumerate(g)}
    size=len(X)+len(g)
    assert size==m*E+len(roots)-1
    matrix=zero(size)

    spatial=zero(E)
    for v in box:
        for i,j in combinations(range(3),2):
            if (v,i) not in edge or (v,j) not in edge:
                continue
            outer(spatial,[(edge[v,i],1),(edge[step(v,i),j],1),
                           (edge[step(v,j),i],-1),(edge[v,j],-1)])
    if torus:
        lap=zero(N)
        for x,y in ends:
            outer(lap,[(x,1),(y,-1)])
        green=diagonalize([row[1:] for row in lap[1:]],inverse=True)
        green=[[0]*N]+[[0]+row for row in green]
        for i,(x,y) in enumerate(ends):
            for j,(z,w) in enumerate(ends):
                projection=int(i==j)-green[x][z]+green[x][w]+green[y][z]-green[y][w]
                spatial[i][j]=(spatial[i][j]+shift*projection)%P
    for t in range(m):
        for e,(x,y) in enumerate(ends):
            row=[]
            if (t,e) in X:
                row.append((X[t,e],-1))
            if ((t+1)%m,e) in X:
                row.append((X[(t+1)%m,e],1))
            for i,s in ((x,1),(y,-1)):
                if (t,i) in g:
                    row.append((g[t,i],s))
            outer(matrix,row)
        free=[(e,X[t,e]) for e in range(E) if (t,e) in X]
        for e,i in free:
            for f,j in free:
                matrix[i][j]=(matrix[i][j]+alpha*alpha*spatial[e][f])%P
    if len(roots)>1:
        assert diagonalize(matrix)==0
        for r in roots-{0}:
            row=[(X[0,e],green[r][x]-green[r][y])
                 for e,(x,y) in enumerate(ends) if (0,e) in X]
            outer(matrix,row)
    out=diagonalize(matrix)
    expected=1
    for v in box:
        frequencies=sum(oscillator(j,n if torus else 2*n) for j,n in zip(v,sides))
        multiplicity=(2 if any(v) else 3) if torus else max(0,sum(j!=0 for j in v)-1)
        for s in range(m):
            value=oscillator(s,m)+alpha*alpha*(frequencies+shift)
            expected=expected*pow(value,multiplicity,P)%P
    assert out==expected and expected!=0,(sides,m,torus,out,expected)
    print("periodic" if torus else "open",sides,"m",m,"roots",len(roots),
          "dimension",size,"det mod",P,out)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    for m in (1,2):
        check((4,5,3),m,False,False)
        check((4,4,4),m,True,False)
        check((4,4,4),m,True,True)

