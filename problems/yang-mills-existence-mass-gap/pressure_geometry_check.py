#!/usr/bin/env python3
"""Independent geometric tests for the Wilson pressure comparison.

Finite cells are built with all their lower-dimensional faces, including
a 4D annulus and codimension-two joins. The tests use exact integers,
modular determinants for one color, and SO(3) derivatives in double
precision. They do not estimate the infinite-lattice pressure.
"""
from collections import deque
from itertools import combinations, product
from math import cos, log, prod, sin, sqrt

P = 1000003


def step(x, i, h):
    return x[:i]+(x[i]+h,)+x[i+1:]


def geometry(d,s,cells):
    vertices = set()
    edges = set()
    faces = set()
    top = set()
    interpolation = {}
    for corner in cells:
        base = tuple(s*v for v in corner)
        for loc in product(range(s+1),repeat=d):
            x = tuple(i+j for i,j in zip(base,loc))
            vertices.add(x)
            forward = [i for i in range(d) if loc[i]<s]
            for i in forward:
                e = x,i
                edges.add(e)
                # Coefficients times s**d of multilinear interpolation.
                tr = [j for j in range(d) if j!=i]
                a = {}
                for bits in product((0,1),repeat=d-1):
                    y = base
                    w = 1
                    for j,b in zip(tr,bits):
                        y = step(y,j,s*b)
                        w *= loc[j] if b else s-loc[j]
                    if w:
                        a[y,i] = w
                        top.add((y,i))
                assert sum(a.values())==s**(d-1)
                assert e not in interpolation or interpolation[e]==a
                interpolation[e]=a
            for i,j in combinations(forward,2):
                faces.add(((x,i),(step(x,i,1),j),(step(x,j,1),i),(x,j)))
    roots = {v for v in vertices if all(a%s==0 for a in v)}
    return vertices,edges,faces,roots,top,interpolation


def line(x,i,h):
    return {(step(x,i,k),i):1 for k in range(h)}


def add(rows):
    out = {}
    for a, row in rows:
        for j, x in row.items():
            out[j] = out.get(j,0)+a*x
    return {k:v for k,v in out.items() if v}


def apply(row,v):
    return sum(a*v[k] for k,a in row.items())


def sparse_det_abs_sq(rows,columns):
    # Squaring removes permutation signs and all orientation conventions.
    assert len(rows)==len(columns)
    idx = {e:i for i,e in enumerate(sorted(columns))}
    basis={}
    det=1
    for row in rows:
        rem = {idx[e]:z%P for e,z in row.items() if z%P}
        while rem:
            j=min(rem)
            a=rem[j]
            if j not in basis:
                inv=pow(a,-1,P)
                basis[j]={i:(b*inv)%P for i,b in rem.items()}
                det=(det*a)%P
                break
            for i,b in basis[j].items():
                c=(rem.get(i,0)-a*b)%P
                if c:
                    rem[i]=c
                else:
                    rem.pop(i,None)
        else:
            return 0
    return det**2%P


def section(data,d,s):
    vertices,edges,_,roots,top,interp=data
    constraints=[]
    free=[]
    top_rows=[line(x,i,s) for x,i in top]
    b={e:j+1 for j,e in enumerate(sorted(top))}
    fine={e:apply(row,b) for e,row in interp.items()}
    for x,i in top:
        assert apply(line(x,i,s),fine)==s**d*b[x,i]
    seen=set(roots)
    detgrad=jac=1
    mids=0
    stars={k:0 for k in range(1,d+1)}
    t=s//2
    while t:
        for k in range(1,d+1):
            for x in sorted(vertices):
                if any(a%t for a in x):
                    continue
                dirs = [i for i in range(d) if x[i]%(2*t)]
                if len(dirs)!=k:
                    continue
                source = [step(x,i,sgn*t) for i in dirs for sgn in (-1,1)]
                assert x not in seen and all(u in seen for u in source)
                seen.add(x)
                incoming = []
                for i in dirs:
                    incoming.append(line(step(x,i,-t),i,t))
                    incoming.append({e:-a for e,a in line(x,i,t).items()})
                p=add((1,row) for row in incoming)
                constraints.append(p)
                # Actual incidence on all fine edges must collapse to the star.
                incidence={}
                for (u,i),a in p.items():
                    v=step(u,i,1)
                    incidence[u]=incidence.get(u,0)+a
                    incidence[v]=incidence.get(v,0)-a
                assert {k:v for k,v in incidence.items() if v}=={x:-2*k,**{u:1 for u in source}}
                assert apply(p,fine)==0
                detgrad*=2*k
                stars[k]+=1
                if k==1:
                    mids+=1
                else:
                    free.extend(incoming[:-1])
                    jac*=2*k
        t//=2
    assert seen==vertices
    assert len(free)==len(edges)-len(vertices)+len(roots)-len(top)
    extracted=sparse_det_abs_sq(free+constraints+top_rows,edges)
    assert extracted==pow(2,2*mids,P)
    assert (jac**2*extracted-detgrad**2)%P==0
    return len(free),stars,jac%P


def gram(rows, indices):
    mat={i:{} for i in indices}
    for row in rows:
        for i,a in row.items():
            if i not in mat:
                continue
            for j,b in row.items():
                if j in mat:
                    mat[i][j]=mat[i].get(j,0)+a*b
    return {i:{j:a%P for j,a in row.items() if a%P} for i,row in mat.items()}


def det(a):
    # Symmetric Schur elimination, sparsest available nonzero diagonal first.
    value=1
    while a:
        p=min((i for i,r in a.items() if r.get(i,0)), key=lambda i:len(a[i]))
        row=a.pop(p)
        pivot=row.pop(p)
        value=value*pivot%P
        inv=pow(pivot,-1,P)
        for i,z in row.items():
            r=a[i]
            r.pop(p)
            c=z*inv%P
            for j,b in row.items():
                x=(r.get(j,0)-c*b)%P
                if x:
                    r[j]=x
                else:
                    r.pop(j,None)
    return value


def forest_normalization(data):
    vertices,edges,faces,roots,top,_=data
    neighbors = {x:[] for x in vertices}
    div = {x:{} for x in vertices if x not in roots}
    D=[]
    for e in edges:
        u,i=e
        v=step(u,i,1)
        neighbors[u].append((v,e))
        neighbors[v].append((u,e))
        d={}
        if u in div:
            div[u][e]=d[u]=1
        if v in div:
            div[v][e]=d[v]=-1
        D.append(d)
    T=set()
    queue=deque(roots)
    seen=set(queue)
    while queue:
        u=queue.popleft()
        for v,e in neighbors[u]:
            if v not in seen:
                seen.add(v)
                T.add(e)
                queue.append(v)
    assert len(T)==len(vertices)-len(roots)
    curls=[{a:1,b:1,c:-1,d:-1} for a,b,c,d in faces]
    rows=curls+[line(x,i,2) for x,i in top]
    # A rooted forest gives a different gauge with coordinate determinant 1.
    L=det(gram(D,div))
    Q=det(gram(rows+list(div.values()),edges))
    reduced=det(gram(rows,edges-T))
    assert Q == (L**2*reduced)%P and Q!=0
    assert Q != (L*reduced)%P
    return L,Q,reduced


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def derivative(x):
    # Right-trivialized derivatives of exp(x) and of the common frame.
    a,b,c=x
    A=[[0,-c,b],[c,0,-a],[-b,a,0]]
    B=multiply(A,A)
    t=sqrt(a*a+b*b+c*c)
    def f(u,v):
        return [[float(i==j)+u*A[i][j]+v*B[i][j] for j in range(3)] for i in range(3)]
    return f((1-cos(t))/t**2,(t-sin(t))/t**3), f(sin(t)/t,(1-cos(t))/t**2)


def realdet(a):
    out=1.
    n=len(a)
    for i in range(n):
        j=max(range(i,n),key=lambda j:abs(a[j][i]))
        a[i],a[j]=a[j],a[i]
        out*=abs(a[i][i])
        for j in range(i+1,n):
            c=a[j][i]/a[i][i]
            for l in range(i,n):
                a[j][l]-=c*a[i][l]
    return out


def star():
    tests=0
    for q in (2,4,6,8):
        points=[(0.12*(j+1),0.42*cos(j*1.1),0.7*sin(j+1.)) for j in range(q-1)]
        points.append(tuple(-sum(c) for c in zip(*points)))
        trsum=-2*sum(v*v for x in points for v in x)
        expected=trsum*(1/24+1/(12*q))
        for s in (1./20,1./40,1./80):
            mat=[[0.]*(3*q) for _ in range(3*q)]
            for i,x in enumerate(points):
                a,b=derivative(tuple(s*r for r in x))
                for u,v in product(range(3),repeat=2):
                    mat[3*i+u][3*(q-1)+v]=b[u][v]
                    for j in range(q-1):
                        mat[3*i+u][3*j+v]=(int(i==j)-int(i==q-1))*a[u][v]
            observed=log(realdet(mat)/q**3)/(s*s)
            assert abs(observed-expected)<=0.4*s*s
            assert abs(observed-expected)<abs(observed-trsum/24)
            tests+=1
    return tests


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    print("Nonlinear SO(3) star checks",star(),flush=True)
    for s,cells in ((4,[(0,0,0,0)]),(4,[(0,0,0,0),(1,1,0,0)]),
                    (2,[(x,y,0,0) for x,y in product(range(3),repeat=2) if (x,y)!=(1,1)])):
        data=geometry(4,s,cells)
        print("Mesh, cells, vertices, edges, faces, free, stars, Jacobian residue",
              s,len(cells),*(len(x) for x in data[:3]),*section(data,4,s),flush=True)
        if s==2:
            print("Rooted forest normalization, modulo",P,forest_normalization(data))
