"""A small exact verifier for A15. Standard library only. No floating point geometry.

Coordinates are doubled in O. A linear score perturbation at site s is
u.(x-s)+b. The intercept b (slot 3) is in physical units here.
"""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
from operator import add

O=((0,0,0),(2,2,2),(1,0,2),(3,0,2),(2,1,0),(2,3,0),(0,2,1),(0,2,3))
REP=(0,2)
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    a,b,c=x;d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def det(x,y,z):return dot(x,cross(y,z))
def inv(rows):
    a,b,c=rows
    d=det(a,b,c)
    if d==0: return None
    return tuple(zip(*[tuple(F(a,d) for a in v) for v in (cross(b,c),cross(c,a),cross(a,b))]))
def surroundings(i):
    for z in product(range(-1,2),repeat=3):
        for j,x in enumerate(O):
            r=tuple(a+4*b-c for a,b,c in zip(x,z,O[i]))
            if dot(r,r)<=16: yield j,r

@lru_cache(None)
def sites(i):
    return sorted(((j,r) for j,r in surroundings(i) if dot(r,r)<=6),key=lambda a:dot(a[1],a[1]))
def shift(i,j,t):return (int(i>=2)-int(j>=2))*(F(5,4)-t)
def rhs(i,j,r,t):return F(dot(r,r),4)+shift(i,j,t)
def coords(i,tri,t):
    C=sites(i)
    L=inv([C[j][1] for j in tri])
    h=[rhs(i,*C[j],t) for j in tri]
    return tuple(dot(row,h) for row in L)

@lru_cache(None)
def diagram(i):
    """Exhaustive triple test. All inequalities checked at both ends of a rational bracket."""
    C=sites(i); n=len(C)
    assert C[0]==(i,(0,0,0)) and n==(13 if i==0 else 15)
    lo,hi=F(12599,10000),F(126,100)
    assert lo**3<2<hi**3
    # The bounding polyhedron is bounded: its normals span, with positive dependence.
    assert all(sum(x[1][k] for x in C)==0 for k in range(3))
    T=[]
    for tri in combinations(range(1,n),3):
        if inv([C[j][1] for j in tri]) is None:continue
        ends=[coords(i,tri,t) for t in (lo,hi)]
        margin=[min(rhs(i,j,r,t)-dot(r,p) for p,t in zip(ends,(lo,hi)))
                for k,(j,r) in enumerate(C) if k and k not in tri]
        if min(margin)<0:
            assert any(max(rhs(i,j,r,t)-dot(r,p) for p,t in zip(ends,(lo,hi)))<0
                       for k,(j,r) in enumerate(C) if k and k not in tri)
            continue
        assert min(margin)>0
        # Omitted displacements of length >2 in physical units are strictly slack
        # since |vertex| < 3/4 and the weight difference is below 1/100.
        assert all(dot(p,p)<F(9,16) for p in ends)
        for j,r in surroundings(i):
            if dot(r,r)>6:
                assert all(dot(r,p)<rhs(i,j,r,t) for p,t in zip(ends,(lo,hi)))
        T.append(tri)
    assert len(T)==(20 if i==0 else 24)
    faces=[]
    for j in range(1,n):
        f=[t for t in T if j in t]; path=[f.pop(0)]
        while f:
            adj=next(x for x in f if len(set(x)&set(path[-1]))==2)
            f.remove(adj);path.append(adj)
        assert len(set(path[0])&set(path[-1]))==2
        if det(*(coords(i,x,lo) for x in path[:3]))<0:path.reverse()
        assert all(det(*(coords(i,path[k],lo) for k in (0,v,v+1)))>0 for v in range(1,len(path)-1))
        faces.append(path)
    assert Counter(map(len,faces))==({5:12} if i==0 else {5:12,6:2})
    return T,faces

# Sparse scalar second jets; the upper triangular entries are derivatives, not Taylor coefficients.
def incr(a,b,s=1):
    if not s:return
    for k,v in b.items():
        if v:a[k]=a.get(k,0)+v*s
def outeradd(h,a,b,s):
    """Add s*(ab^t+ba^t)."""
    if not s:return
    for j,x in a.items():
        if x:
            for k,y in b.items():
                if not y:continue
                key=(j,k) if j<=k else (k,j)
                h[key]=h.get(key,0)+s*x*y*(2 if j==k else 1)
def cp(j,k):return {(4*j+k):2,k:-2}
def dl(j,r):return {3:2,4*j+3:-2,**{4*j+k:r[k] for k in range(3) if r[k]}}
def vertex(i,tr,t):
    C=sites(i);v=coords(i,tr,t)
    M=inv([C[j][1] for j in tr])
    g=[{} for _ in v];h=[{} for _ in v]
    for a,j in enumerate(tr):
        m=dl(j,C[j][1])
        for k,x in enumerate(v):incr(m,cp(j,k),-x)
        for k,row in enumerate(M):incr(g[k],m,row[a])
    for a,j in enumerate(tr):
        for l in range(3):
            for k,row in enumerate(M):outeradd(h[k],cp(j,l),g[l],-row[a])
    return v,g,h
def wedge(L,R,N):
    """N dot (L cross R)."""
    x,u,h=L;y,v,k=R
    g={};H={}
    for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
        for j,l,s in ((b,c,N[a]),(c,b,-N[a])):
            if not s:continue
            incr(g,u[j],s*y[l]);incr(g,v[l],s*x[j])
            incr(H,h[j],s*y[l]);incr(H,k[l],s*x[j])
            outeradd(H,u[j],v[l],s)
    return det(N,x,y),g,H
def sample(i,t,face_data=None):
    """Polynomial extensions off the true root, not new diagram evaluations."""
    C=sites(i); T,Faces=diagram(i)
    U={tr:vertex(i,tr,t) for tr in T}
    A={4:0,5:0,6:0};G={m:{} for m in A};H={m:{} for m in A}
    V=0;B={};J={}
    for j,f in enumerate(Faces,1):
        l,N=C[j];m=dot(N,N)
        b=rhs(i,l,N,t);db=dl(j,N); alpha={}
        for k,x in enumerate(N):incr(alpha,cp(j,k),F(x,m))
        z=0;g={};h={}
        for x,y in zip(f,f[1:]+f[:1]):
            z0,g0,h0=wedge(U[x],U[y],N)
            z+=z0/(2*m);incr(g,g0,F(1,2*m));incr(h,h0,F(1,2*m))
        if face_data is not None:face_data.append((z,g.copy()))
        # A = sqrt(m) z (1 + (|dN|^2/m-alpha^2)/2) to second order.
        A[m]+=z;incr(G[m],g);incr(H[m],h)
        for k in range(3):outeradd(H[m],cp(j,k),cp(j,k),z/(2*m))
        outeradd(H[m],alpha,alpha,-z/2)
        # V = (b+db) z / (3(1+alpha)).
        V+=b*z/3
        grad=dict(g);incr(grad,alpha,-z)
        incr(B,grad,b/3);incr(B,db,z/3)
        incr(J,h,b/3)
        outeradd(J,alpha,grad,-b/3);outeradd(J,db,grad,F(1,3))
    return A,G,H,V,B,J

# Cubic field and three basis components 1,sqrt(5),sqrt(6). All necessary
# operations are linear in area, so no products of square roots are required.
ZERO=(0,0,0);ONE=(1,0,0)
def plus(x,y):return (x[0]+y[0],x[1]+y[1],x[2]+y[2])
def times(x,k):return tuple(z*k for z in x)
def mul(x,y):
    a,b,c=x; d,e,f=y
    return (a*d+2*(b*f+c*e),a*e+b*d+2*c*f,a*f+b*e+c*d)
def interp(y):
    # Interpolate at 0,1,2,3 and reduce t^3=2.
    a,b,c,d=y
    h=(d-3*c+3*b-a)*F(1,6)
    g=(c-2*b+a)*F(1,2)-3*h
    return (a+2*h,b-a-g-h,g)
def gather(D):
    return {k:interp([d.get(k,0) for d in D]) for k in set().union(*D)}
def interp_cell(i):
    data=[sample(i,t) for t in range(4)]
    A,G,H,V,B,J=zip(*data)
    assert interp(V)==ONE
    out=[]
    for m in (4,5,6):
        z=2 if m==4 else 1
        out.append((times(interp([a[m] for a in A]),z),
           {k:times(v,z) for k,v in gather([a[m] for a in G]).items()},
           {k:times(v,z) for k,v in gather([a[m] for a in H]).items()}))
    return out,gather(B),gather(J)
def orient():
    """Linear signed permutations with the translation chosen to map the A15 set."""
    out=[]
    for p in permutations(range(3)):
        for sgn in product((-1,1),repeat=3):
            for h in (0,2):
                Z=[tuple((sgn[k]*x[p[k]]+h)%4 for k in range(3)) for x in O]
                if set(Z)!=set(O):continue
                out.append((p,sgn,tuple(O.index(x) for x in Z)))
    assert len(out)==48
    for i,N in [(0,2),(2,6)]:
        assert len({a[i] for p,s,a in out})==N
    return out
GROUP=orient()
def mapped(i,g):
    p,s,a=g
    out=[]
    for j,r in sites(i):
        y=tuple(s[k]*r[p[k]] for k in range(3))
        t=sites(a[i]).index((a[j],y))
        for k in range(4):
            w=p.index(k) if k!=3 else 3
            out.append((4*t+w,s[w] if k!=3 else 1))
    return out
def augmented():
    E={i:interp_cell(i) for i in REP}
    # The total derivatives wrt all intercepts at the two 12-cells give D and L.
    D=(0,0,0);L=[ZERO]*3
    for i,(AGH,B,J) in E.items():
        z=2 if i==0 else 6
        for t,(j,r) in enumerate(sites(i)):
            if j>=2:continue
            if i==0:D=plus(D,times(B[4*t+3],z))
            for k,(_,G,_) in enumerate(AGH):L[k]=plus(L[k],times(G.get(4*t+3,ZERO),z))
    assert D[0]==D[1]==0 and D[2]>0
    pressure=[mul(v,(0,F(1,2*D[2]),0)) for v in L]
    assert pressure==[(0,0,-1),(0,0,2),(0,0,-F(4,3))]
    result={}
    for i,(AGH,B,J) in E.items():
        R={}
        for a in range(len(sites(i))*4):
            for b in range(a,len(sites(i))*4):
                ab=(a,b)
                Z=[plus(H.get(ab,ZERO),times(mul(pressure[k],J.get(ab,ZERO)),-int(i==0)))
                   for k,(_,G,H) in enumerate(AGH)]
                Z[0]=plus(Z[0],times(mul(B.get(a,ZERO),B.get(b,ZERO)),2))
                sc=F(2,5)**((a%4==3)+(b%4==3))
                R[ab]=tuple(v*sc for z in Z for v in z)
        result[i]=R
    return result,pressure,E
if __name__=='__main__':
    H,P,E=augmented()
    print('pressure',P)
    print('area components',[[v[0] for v in E[i][0]] for i in REP])
    print('entries',sum(map(len,H.values())))
