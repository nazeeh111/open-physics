"""Exact flat 40-site construction. Integer coordinates, rational support bounds.
Run with assertions enabled. The input seeds are rounded screen outputs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import isqrt

Q=10**14
R=10**18
SEEDS=((58561539405450,)*3,(10061782417847,)*3,
       (16526198979858,42236463696790,24035927217172))
# Coordinates divided by Q and weights divided by Q, in a period-one cube.
W=(262655923513,-490241276364,0)
EPS=200
CORNERS=tuple((W[0]+i*EPS,W[1]+j*EPS,0) for i,j in product((-1,1),repeat=2))

def orbit(seed):
    points=[seed]
    for x,y,z in points:
        for v in ((z,x,y),(x+Q//2,Q//2-y,-z),(-x,-y,-z)):
            w=tuple(a%Q for a in v)
            if w not in points:points.append(w)
    return points

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

def cross(a,b):
    x,y,z=a
    u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u

def det(x,y,z):
    return dot(x,cross(y,z))

def planes(points,rep):
    normals=[]
    types=[]
    for j,orb in enumerate(points):
        for y in orb:
            for u in product((-1,0,1),repeat=3):
                n=tuple(b+k*Q-a for a,b,k in zip(rep,y,u))
                m=dot(n,n)
                if 0<m and 25*m<=9*Q*Q:
                    normals.append(n)
                    types.append(j)
    return normals,types

def vertex(t,n,b):
    i,j,k=t
    a,c,e=n[i],n[j],n[k]
    x,y,z=cross(c,e),cross(e,a),cross(a,c)
    d=dot(a,x)
    if not d:return None
    w=tuple(b[i]*x[p]+b[j]*y[p]+b[k]*z[p] for p in range(3))
    if d<0:w=tuple(-r for r in w);d=-d
    return w,d

def slack(t,v,n,b):
    x,d=v
    return min(d*b[k]-dot(x,g) for k,g in enumerate(n) if k not in t)

def graph(n,b):
    vertices={}
    for t in combinations(range(len(n)),3):
        v=vertex(t,n,b)
        if not v:continue
        gap=slack(t,v,n,b)
        if gap>=0:
            assert gap>0
            vertices[t]=v
    assert vertices
    edges=Counter(e for t in vertices for e in combinations(t,2))
    assert set(edges.values())=={2}
    faces={}
    for k in sorted({i for t in vertices for i in t}):
        pool=[t for t in vertices if k in t]
        path=[pool.pop()]
        while pool:
            u=next(t for t in pool if len(set(t)&set(path[-1]))==2)
            pool.remove(u)
            path.append(u)
        assert len(path)>=3 and len(set(path[0])&set(path[-1]))==2
        if det(*(vertices[t][0] for t in path[:3]))<0:path.reverse()
        faces[k]=path
    assert len(vertices)==2*len(faces)-4
    return list(vertices),faces

def volume(n,b,triples,faces):
    assert min(b)>0
    X={}
    for t in triples:
        v=vertex(t,n,b)
        assert slack(t,v,n,b)>0
        x,d=v
        # All vertices have norm < 1/4 in the period-one frame.
        assert 4*dot(x,x)<(Q*d)**2
        X[t]=(x,2*Q*d)
    V=F(0)
    for face in faces.values():
        x,p=X[face[0]]
        for a,b in zip(face[1:],face[2:]):
            y,q=X[a]
            z,r=X[b]
            D=det(x,y,z)
            assert D>0
            V+=F(D,6*p*q*r)
    return V,X

def product_bounds(x,y):
    terms=[a*b for a in x for b in y]
    return min(terms),max(terms)

def area(n,triples,faces,vertices):
    # Each component of each vertex is affine in both unknown weights.
    box={}
    for t in triples:
        coords=[]
        for k in range(3):
            vals=[X[t][0][k]*R//X[t][1] for X in vertices]
            coords.append((min(vals),max(vals)+1))
        box[t]=coords
    lo=hi=F(0)
    for k,cycle in faces.items():
        # Project the sum of cross products onto the outward normal.
        a=b=0
        for s,t in zip(cycle,cycle[1:]+cycle[:1]):
            x,y=box[s],box[t]
            for i in range(3):
                j,l=(i+1)%3,(i+2)%3
                u,v=product_bounds(x[j],y[l])
                w,z=product_bounds(x[l],y[j])
                h=n[k][i]
                p,q=(u-z)*h,(v-w)*h
                a+=min(p,q)
                b+=max(p,q)
        assert 0<a<=b
        root=isqrt(dot(n[k],n[k])*R**2)
        lo+=F(a,2*R*(root+1))
        hi+=F(b,2*R*root)
    return lo,hi

def normalize():
    # 40^(2/3) multiplies physical area when the cube volume becomes 40.
    a,b=10*R,12*R
    X=1600*R**3
    while a+1<b:
        m=(a+b)//2
        if m**3<X:a=m
        else:b=m
    assert a**3<X<b**3
    return F(a,R),F(b,R)

def verify():
    points=[orbit(x) for x in SEEDS]
    assert list(map(len,points))==[8,8,24]
    assert len({x for p in points for x in p})==40
    assert all(100*abs(w)<Q for h in CORNERS for w in h)
    cells=Counter()
    sides=Counter()
    lower=upper=F(0)
    for i,orb in enumerate(points):
        n,types=planes(points,orb[0])
        def offset(h):
            return [dot(g,g)+Q*(h[i]-h[j]) for g,j in zip(n,types)]
        triples,faces=graph(n,offset(W))
        values=[];vertices=[]
        for h in CORNERS:
            V,X=volume(n,offset(h),triples,faces)
            values.append(V)
            vertices.append(X)
        if i<2:
            assert any(types[k]==2 for k in faces)
            assert values[0]<F(1,40)<values[3]
            print('orbit',i,'opposite corner volume margins >',
                  min(F(1,40)-values[0],values[3]-F(1,40))*10**15//1,'/ 10^15')
        m=len(orb)
        cells[len(faces)]+=m
        for path in faces.values():sides[len(path)]+=m
        a,b=area(n,triples,faces,vertices)
        lower+=m*a;upper+=m*b
    assert cells=={13:32,16:8}
    assert sides=={4:48,5:384,6:112}
    a,b=normalize()
    lo=lower*a/40;hi=upper*b/40
    assert F('5.322027940357')<lo<hi<F('5.322027941660')
    D=10**12
    print('cell counts',sorted(cells.items()))
    print('shared faces',sorted((k,v//2) for k,v in sides.items()))
    print('full mean area numerators',lo*D//1,hi*D//1+1,'denominator',D)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Verification requires assertions. Disable Python optimization.')
    verify()
