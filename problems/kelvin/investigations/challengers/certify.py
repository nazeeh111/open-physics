"""Integer verification of periodic quadratic fans with no symmetry assumptions."""

if not __debug__:
    raise RuntimeError('Verification requires assertions. Disable Python optimization.')

from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
from pathlib import Path
import gzip,json,sys

def add(x,y):return x[0]+y[0],x[1]+y[1],x[2]+y[2]
def sub(x,y):return x[0]-y[0],x[1]-y[1],x[2]-y[2]
def mul(x,n):return x[0]*n,x[1]*n,x[2]*n
def dot(x,y):return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
def cross(x,y):return x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]
def weighted(vs,c):return tuple(sum(a*b for a,b in zip(c,u)) for u in zip(*vs))
def multi(x):return factorial(sum(x))//(factorial(x[0])*factorial(x[1])*factorial(x[2]))

# Bernstein products for two quadratic polynomials. The output is scaled by 12.
D2=((2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1))
D4=tuple((4-i-j,i,j) for i in range(5) for j in range(5-i))
TERMS=[]
for i,a in enumerate(D2):
    for j,b in enumerate(D2):
        c=add(a,b)
        ratio,residue=divmod(12*multi(a)*multi(b),multi(c))
        assert residue==0
        TERMS.append((D4.index(c),i,j,ratio))

def controls(c,u,v,cu,cv,uv):
    # Convert Lagrange data to Bézier controls in doubled coordinates.
    def middle(a,b,z):return sub(mul(z,4),add(a,b))
    return mul(c,2),mul(u,2),mul(v,2),middle(c,u,cu),middle(c,v,cv),middle(u,v,uv)

def jacobian(B):
    C,U,V,CU,CV,UV=B
    x=(sub(CU,C),sub(U,CU),sub(UV,CV))
    y=(sub(CV,C),sub(UV,CU),sub(V,CV))
    return [mul(add(cross(x[i],y[j]),cross(x[j],y[i])),2)
            for i,j in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))]

def product12(P,Q):
    coeff=[0]*15
    for k,i,j,w in TERMS:coeff[k]+=w*dot(P[i],Q[j])
    return coeff

def cones(B,J,x,y):
    # Returned quantities are 1080 times the cone volumes in this integer lift.
    left=product12([sub(p,x) for p in B],J)
    right=product12([sub(y,p) for p in B],J)
    assert min(left)>0 and min(right)>0
    return sum(left),sum(right)

def unpack(doc):
    def vector(x):
        assert len(x)==3 and all(type(a) is int for a in x)
        return tuple(x)
    X=[mul(vector(x),2) for x in doc['sites']]
    L=[vector(x) for x in doc['periods']]
    assert len(L)==3
    D=8*dot(L[0],cross(L[1],L[2]))
    assert D>0
    edges=[Counter() for _ in X]
    walls=[]
    contacts=set()
    for i,j,a,b,c,z,ring in doc['faces']:
        assert type(i) is int and type(j) is int and 0<=i<len(X) and 0<=j<len(X)
        h=weighted(L,vector([a,b,c]))
        assert (i,j,a,b,c)<(j,i,-a,-b,-c)
        assert (i,j,a,b,c) not in contacts
        contacts.add((i,j,a,b,c))
        center=vector(z)
        cycles=[tuple(map(vector,r)) for r in ring]
        assert len(cycles)>=3 and len({r[0] for r in cycles})==len(cycles)
        patches=[]
        for (u,cu,uv),(v,cv,_) in zip(cycles,cycles[1:]+cycles[:1]):
            assert u!=v
            edges[i][u,uv,v]+=1
            edges[j][sub(v,h),sub(uv,h),sub(u,h)]+=1
            patches.append(controls(center,u,v,cu,cv,uv))
        walls.append((i,j,X[i],add(X[j],mul(h,2)),patches))
    degrees=Counter(t for i,j,*_ in walls for t in (i,j))
    for i,e in enumerate(edges):
        assert e and set(e.values())=={1}
        assert all(e[v,m,u]==1 for u,m,v in e)
        vertices=Counter(u for u,m,v in e)
        assert set(vertices.values())=={3}
        assert degrees[i]+len(vertices)-len(e)//2==2
        graph=defaultdict(set)
        for u,m,v in e:graph[u].add(v)
        queue=[next(iter(vertices))]
        seen=set(queue)
        for u in queue:
            for v in graph[u]:
                if v not in seen:queue.append(v);seen.add(v)
        assert len(seen)==len(vertices)
    return D,X,walls,sum(map(len,edges))//2

def volumes(walls,n):
    adjacency=defaultdict(list)
    volumes=[0]*n
    flux=[]
    for k,(i,j,x,y,patches) in enumerate(walls):
        adjacency[i].append((j,k,-1))
        adjacency[j].append((i,k,1))
        g=(0,0,0)
        for B in patches:
            J=jacobian(B)
            l,r=cones(B,J,x,y)
            volumes[i]+=l
            volumes[j]+=r
            g=add(g,weighted(J,(3,1,1,2,2,1)))
        axis=max(range(3),key=lambda s:abs(g[s]))
        assert g[axis]!=0
        flux.append((axis,g[axis]))
    return volumes,adjacency,flux

def correction(D,n,V,adj,flux):
    # The root absorbs the sum of the child errors. The signed through-volume
    # of a displacement d times the central barycentric coordinate is d.g/60.
    need=[1080*D-n*v for v in V]
    assert sum(need)==0
    parent={0:None}
    queue=[0]
    for i in queue:
        for j,k,s in adj[i]:
            if j not in parent:
                parent[j]=i,k,s
                queue.append(j)
    assert len(parent)==n
    moves={}
    for j in reversed(queue[1:]):
        i,k,s=parent[j]
        axis,g=flux[k]
        moves[k]=(axis,F(need[j],18*n*s*g))
        need[i]+=need[j]
    assert need[0]==0
    return moves

@lru_cache(None)
def weights(k):
    d=4*k
    # index encodes lambda_1 and lambda_2 exponents in base 64
    return {i*64+j:factorial(i)*factorial(j)*factorial(d-i-j)
            for i in range(d+1) for j in range(d+1-i)}

def binomial(k):
    if k==0:return F(1)
    return binomial(k-1)*F(3-2*k,2*k)
TAYLOR=[binomial(k) for k in range(14)]
GRID=10**16

def area_bounds(J,den):
    S=product12(J,J)
    # The binomial expansion is used only inside the verified unit disk.
    q=isqrt((max(S)+min(S))//24)
    H=12*q*q
    assert H>0
    rho=F(max(abs(v-H) for v in S),H)
    assert rho<1
    coeff=[(a[1]*64+a[2],multi(a)*(s-H)) for s,a in zip(S,D4)]
    P={0:1}
    integral=F(1,2)
    for k in range(1,13):
        A=defaultdict(int)
        for j,v in P.items():
            for b,w in coeff:A[j+b]+=v*w
        P=A
        tab=weights(k)
        moment=sum(v*tab[j] for j,v in P.items())
        integral+=TAYLOR[k]*F(moment,H**k*factorial(4*k+2))
        error=abs(TAYLOR[k+1])*rho**(k+1)/(2*(1-rho))
        if error*10**8<1:break
    lo=q*(integral-error)
    hi=q*(integral+error)
    assert lo>0
    return lo*GRID//den**2,hi*GRID//den**2+1,k,rho

def scale_factor(D,n):
    # Bracket (n/D)^(2/3), including the determinant of the rounded lattice.
    R=10**48
    x=n*n*R**3
    a,b=0,1
    while b**3*D**2<=x:b*=2
    while b>a+1:
        m=(a+b)//2
        if m**3*D**2<=x:a=m
        else:b=m
    assert a>0 and a**3*D**2<=x<b**3*D**2
    return F(a,R),F(b,R)

def certify(doc):
    D,X,walls,seams=unpack(doc)
    n=len(X)
    V,adj,flux=volumes(walls,n)
    shifts=correction(D,n,V,adj,flux)
    final=[F(0) for _ in X]
    lo=hi=0
    site_lo=[0]*n
    site_hi=[0]*n
    degree=0
    rho=F(0)
    triangles=0
    for k,(i,j,x,y,patches) in enumerate(walls):
        axis,t=shifts.get(k,(0,F(0)))
        p,d=t.numerator,2*t.denominator
        delta=[0,0,0]
        delta[axis]=p
        for B in patches:
            R=[add(mul(q,d),mul(delta,a[0])) for q,a in zip(B,D2)]
            J=jacobian(R)
            l,r=cones(R,J,mul(x,d),mul(y,d))
            final[i]+=F(l,d**3)
            final[j]+=F(r,d**3)
            a,b,m,s=area_bounds(J,d)
            lo+=a
            hi+=b
            for site in (i,j):
                site_lo[site]+=a
                site_hi[site]+=b
            degree=max(degree,m)
            rho=max(rho,s)
            triangles+=1
    assert all(v*n==1080*D for v in final)
    assert triangles==seams
    a,b=scale_factor(D,n)
    low=a*F(2*lo,n*GRID)
    high=b*F(2*hi,n*GRID)
    degree_by_site=Counter(t for i,j,*_ in walls for t in (i,j))
    pairs=sum(degree_by_site[i]==degree_by_site[j]==15 and len(P)==6 for i,j,x,y,P in walls)
    assert sum(site_lo)==2*lo and sum(site_hi)==2*hi
    classes={}
    for count in set(degree_by_site.values()):
        ids=[i for i in range(n) if degree_by_site[i]==count]
        left=a*F(sum(site_lo[i] for i in ids),GRID)
        right=b*F(sum(site_hi[i] for i in ids),GRID)
        classes[count]=[left*10**12//1,right*10**12//1+1]
    n15=Counter()
    for i,j,*_ in walls:
        if degree_by_site[i]==15:n15[j]+=1
        if degree_by_site[j]==15:n15[i]+=1
    histogram=Counter(n15[k] for k,d in degree_by_site.items() if d==12)
    return dict(cells=n,faces=len(walls),triangles=triangles,
                types=dict(Counter(degree_by_site.values())),sides=dict(Counter(len(w[-1]) for w in walls)),
                hexagons_15_15=pairs,areas_by_type=classes,neighbors_15_of_12=dict(histogram),
                max_degree=degree,max_relative_millionths=10**6*rho//1+1,
                lower=low*10**12//1,upper=high*10**12//1+1,denominator=10**12)

if __name__=='__main__':
    for name in sys.argv[1:]:
        record=json.loads(gzip.decompress(Path(name).read_bytes()))
        print(name,json.dumps(certify(record),sort_keys=True),flush=True)
