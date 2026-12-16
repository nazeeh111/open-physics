#!/usr/bin/env python3
"""Finite controls for The first correction to the Gaussian pressure of Wilson theory.

Python 3, standard library. Matrix and Wick checks use exact rationals or a
displayed prime field. The Green-function check is a floating-point test.
"""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import sin, cos, pi, fsum, prod


def transpose(A):
    return [list(x) for x in zip(*A)]


def mm(A, B):
    columns = transpose(B)
    return [[sum(x[i]*v for i,v in row) for x in columns]
            for row in [[(i,v) for i,v in enumerate(y) if v] for y in A]]


def plus(A, B):
    return [[a+b for a,b in zip(x,y)] for x,y in zip(A,B)]


def invert(A):
    n = len(A)
    B = [list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        t = next(i for i in range(j,n) if B[i][j])
        B[t], B[j] = B[j], B[t]
        a = B[j][j]
        B[j] = [v/a for v in B[j]]
        for i in range(n):
            if i != j and B[i][j]:
                c = B[i][j]
                B[i] = [v-c*w for v,w in zip(B[i],B[j])]
    return [row[n:] for row in B]


def moddet(A, p):
    A = [[x%p for x in row] for row in A]
    n = len(A)
    result = 1
    for i in range(n):
        j = next((j for j in range(i,n) if A[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            A[i],A[j] = A[j],A[i]
            result = -result
        v = A[i][i]
        result = result*v % p
        inv = pow(v, -1, p)
        for j in range(i+1,n):
            if A[j][i]:
                k = inv*A[j][i] % p
                for z in range(i+1,n):
                    A[j][z] = (A[j][z]-k*A[i][z]) % p
    return result % p


def step(x, i, h=1):
    return x[:i]+(x[i]+h,)+x[i+1:]


def geometry(d, cells=None, r=None):
    # Each parent spatial cell has side two and exactly one refinement.
    if cells is None:
        cells = [(0,)*d]
    vertices = set()
    edges = set()
    faces = set()
    for corner in cells:
        for dx in product(range(3), repeat=d):
            x = tuple(2*a+b for a,b in zip(corner,dx))
            vertices.add(x)
            forward = [j for j in range(d) if dx[j] != 2]
            for i in forward:
                edges.add((x,i))
            for i,j in combinations(forward,2):
                faces.add(((x,i),(step(x,i),j),(step(x,j),i),(x,j)))
    old = sorted(x for x in vertices if all(v%2==0 for v in x))
    lines = [[(x,i),(step(x,i),i)] for x in old for i in range(d) if (x,i) in edges]
    stars = []
    for x in sorted(vertices):
        I = [i for i,v in enumerate(x) if v%2]
        if len(I)>=2:
            stars.append([(e,s) for i in I for e,s in
                          (((step(x,i,-1),i),1),((x,i),-1))])
    extra = []
    if r is not None:
        # Last coordinate is time. Temporal gauge along the first r-1 steps.
        lift = lambda e,j: (e[0]+(j,), e[1])
        stars = [[(lift(e,0),s) for e,s in row] for row in stars]
        lines = [[lift(e,0) for e in line] for line in lines]
        lines += [[(x+(j,),d) for j in range(r)] for x in old]
        extra = [lift(e,j) for e in sorted(edges) for j in range(1,r)]
        extra += [(x+(r-1,),d) for x in sorted(vertices) if x not in old]
        faces = {tuple(lift(e,j) for e in row) for row in faces for j in range(r)}
        for x,i in edges:
            for j in range(r):
                faces.add(((x+(j,),i),(step(x,i)+(j,),d),
                           (x+((j+1)%r,),i),(x+(j,),d)))
        edges = {lift(e,j) for e in edges for j in range(r)}
        edges.update((x+(j,),d) for x in vertices for j in range(r))
        vertices = {x+(j,) for x in vertices for j in range(r)}
        old = [x+(0,) for x in old]
    V = sorted(vertices)
    E = sorted(edges)
    ix = {e:i for i,e in enumerate(E)}
    D = []
    for x,i in E:
        y = step(x,i)
        if r is not None and i==d:
            y = y[:-1]+(y[-1]%r,)
        D.append([int(x==z)-int(y==z) for z in V])
    C = []
    face_data = []
    for face in sorted(faces):
        row = [0]*len(E)
        entries = []
        for k,e in enumerate(face):
            row[ix[e]] = 1 if k<2 else -1
            entries.append((ix[e],row[ix[e]]))
        C.append(row)
        face_data.append(entries)
    assert not any(any(row) for row in mm(C,D))
    B = [[int(e in line) for e in E] for line in lines]
    I = [[int(e==line[0]) for e in E] for line in lines]
    cols = []
    for row in stars:
        for e,sgn in row[:-1]:
            x = [0]*len(E)
            x[ix[e]] = sgn
            x[ix[row[-1][0]]] = -row[-1][1]
            cols.append(x)
    for e in extra:
        cols.append([int(f==e) for f in E])
    Df = [[v for z,v in zip(V,row) if z not in old] for row in D]
    assert len(cols)==len(E)-len(V)+len(old)-len(lines)
    return dict(V=V,E=E,D=D,C=C,B=B,I=I,stars=stars,
                old=old,ix=ix,cols=cols,lines=lines,Df=Df,faces=face_data)


def determinant_test(data):
    p = 1000000007
    C,B,Df = (data[k] for k in ('C','B','Df'))
    cols = data['cols']
    I = data['I']
    H = plus(mm(transpose(C),C),mm(Df,transpose(Df)))
    Q = plus(H,mm(transpose(B),B))
    K = mm(C,transpose(cols+I))
    gram = mm(transpose(K),K)
    for i in range(len(cols),len(gram)):
        gram[i][i] += 1
    J = prod(map(len,data['stars']))
    L = mm(transpose(Df),Df)
    a = moddet(Q,p)*J**2 % p
    b = moddet(gram,p)*moddet(L,p)**2 % p
    assert a==b and a!=0
    assert moddet(H,p)==0
    return len(Q), a


def det3(m):
    a,b,c=m
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))


def contractions(data, cov):
    # SU(2), B_g=24, w4(x)=-|x|^4/24. This test uses free boundaries.
    ans = F(0)
    pairs = list(combinations(range(4),2))
    triples = list(combinations(range(4),3))
    def matrix(A,B):
        return [[si*sj*cov[i][j] for j,sj in B] for i,si in A]
    for face in data['faces']:
        m=matrix(face,face)
        v=list(map(sum,m))
        ans += F(15,24)*sum(v)**2
        ans -= 3*sum(m[i][k]*m[j][l]-m[i][l]*m[j][k]
                    for i,j in pairs for k,l in pairs)
        t=lambda i,j,k: v[j]*m[i][k]-v[k]*m[i][j]
        ans -= 2*sum(t(i,i,j)+t(j,j,i) for i,j in pairs)
        ans -= 4*sum(t(i,j,k)+t(k,j,i) for i,j,k in triples)
        for other in data['faces']:
            u=matrix(face,other)
            ans += 3*sum(det3([[u[i][j] for j in J] for i in I])
                         for I in triples for J in triples)
    return ans


def gauge_comparison(d):
    data=geometry(d)
    D,C=data['D'],data['C']
    cov=invert(plus(mm(transpose(C),C),mm(D,transpose(D))))
    # Rooted Feynman gauge at each of two distinct roots.
    results=[]
    for root in (0,len(data['V'])//2):
        D0=[row[:root]+row[root+1:] for row in D]
        Dplus=mm(invert(mm(transpose(D0),D0)),transpose(D0))
        P=mm(D0,Dplus)
        A=mm([list(map(abs,row)) for row in D0],Dplus)
        E=range(len(cov))
        jac=-sum((1+2*P[i][i])*cov[i][i] for i in E)
        jac+=3*sum(A[i][j]*A[j][i]*cov[i][j] for i in E for j in E)
        results.append(jac+contractions(data,cov))
    # Dyadic gauge with a coordinate spanning tree on the corners.
    cols=data['cols'][:]
    tops=[]
    ix=data['ix']
    for line in data['lines']:
        x,i=line[0]
        if any(x[j] for j in range(i+1,d)):
            tops.append(ix[line[0]])
            cols.append([F(int(e in line),2) for e in data['E']])
    assert len(cols)==len(data['E'])-len(data['V'])+1
    S=transpose(cols)
    CS=mm(C,S)
    g=mm(mm(S,invert(mm(transpose(CS),CS))),cols)
    jac=-4*sum(g[i][i] for i in tops)
    for row in data['stars']:
        jac-=(1+F(2,len(row)))*sum(g[ix[e]][ix[e]] for e,_ in row)
    results.append(jac+contractions(data,g))
    assert len(set(results))==1
    if d==2:
        # Exact single-square expansion. Each face contributes -3/8.
        assert results[0]==-F(3*len(C),8)
    return results[0]


def increments():
    perms = list(permutations(range(3)))
    signs={p:(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2)) for p in perms}
    # U is a 3 by 3 determinant in independent standard Gaussian entries.
    val = F(sum(signs[p]**2 for p in perms))
    for K in range(1,17):
        for inc in (0,1):
            gain=F(0)
            for j in range(inc,K+inc):
                c=F(j,K)
                for p,q,h in product(perms,perms,range(3)):
                    if p[h]==q[h]:
                        gain += signs[p]*signs[q]*prod(c*int(p[k]==q[k])
                                                      for k in range(3) if h!=k)
            factor=1+(2*inc-1)*F(3,2*K)+F(1,2*K*K)
            assert gain/K==factor*val
    return 32


def green(N):
    # Direct separable cosine transform on reflection orbits, with no FFT library.
    m=N//2+1
    mult=[1]+[2]*(m-2)+[1]
    eigen=[4*sin(pi*k/N)**2 for k in range(m)]
    f=[0. if i==j==k==l==0 else 1/(eigen[i]+eigen[j]+eigen[k]+eigen[l])
       for i,j,k,l in product(range(m),repeat=4)]
    W=[[mult[k]*cos(2*pi*x*k/N)/N for k in range(m)] for x in range(m)]
    index=range(m)
    for _ in range(4):
        out=[0.]*len(f)
        size=m**3
        for i in range(size):
            a=f[i::size]
            for j,row in enumerate(W):
                out[i*m+j]=sum(row[k]*a[k] for k in index)
        f=out
    # Sum one direction and one ordered direction pair using cubic symmetry.
    z=f[0]
    w=f[m**3]
    l=z-w
    assert abs(8*l-(1-N**(-4)))<1.e-11
    gh=[]
    cu=[]
    for k,(x,y,z0,w0) in enumerate(product(index,repeat=4)):
        def neighbors(h,s):
            return (f[k+s if h+1<m else k-s],f[k-s if h else k+s])
        xp,xm=neighbors(x,m**3)
        yp,ym=neighbors(y,m**2)
        t=mult[x]*mult[y]*mult[z0]*mult[w0]
        gh.append(t*f[k]*(xp-xm)**2)
        cu.append(t*(f[k]**2-xp*xm)*(2*f[k]+yp+ym))
    L=(3*z*z-w*w)/4-l*(z+2*w/3)
    return 15/16+24*(-z/4-6*L-.5*fsum(gh)+1.5*fsum(cu))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tests=[geometry(4), geometry(3,[(0,0,0),(1,0,0),(0,1,0)]),
           geometry(3,r=2),geometry(2,r=3)]
    print("Determinant dimensions and residues", [determinant_test(t) for t in tests])
    print("Free SU(2) gauge comparisons",*[gauge_comparison(i) for i in (2,3)])
    print("Adapted increment identities",increments())
    # Source for the perturbative comparison is Allés, Feo and Panagopoulos,
    # hep-lat/9801003, equation (10). The value below is a numerical check.
    target=6*16*3*(.0051069297-1/512)
    values=[green(N) for N in (8,16,24,32,40)]
    print("Periodic Green values at 8,16,24,32,40",values)
    print("Perturbative comparison",target)
    assert abs(values[-1]-.90829451247)<1.e-9
    assert abs(values[-1]-target)<2.e-6

