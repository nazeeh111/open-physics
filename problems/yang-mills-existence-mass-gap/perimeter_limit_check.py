#!/usr/bin/env python3
"""Independent finite controls for perimeter-limit.tex. No Monte Carlo.

The flow, matrix and power checks use rational/integer arithmetic.
A floating-point sum is used only as a cross-check of the Neumann
diagonal against the periodic Fourier convention.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import cos, fsum, pi, factorial


def solve(a):
    """Gauss-Jordan elimination on a rational augmented matrix."""
    v = [[Q(y) for y in x] for x in a]
    n = len(v)
    for j in range(n):
        k = next(k for k in range(j,n) if v[k][j])
        v[j],v[k] = v[k],v[j]
        diag = v[j][j]
        v[j] = [x/diag for x in v[j]]
        for i in range(n):
            if i != j and v[i][j]:
                f = v[i][j]
                v[i] = [x-f*y for x,y in zip(v[i],v[j])]
    b = [v[i][-1] for i in range(n)]
    for row in a:
        assert sum(x*y for x,y in zip(row,b)) == row[-1]
    return b


def norm2(p):
    return sum(i*i for i in p)


def adjacent(p):
    for j in range(3):
        for d in (-1,1):
            yield p[:j]+(p[j]+d,)+p[j+1:]


def origin(m,free,table=False):
    """Compute both lattice Green diagonals by orbit reduction."""
    vertices = [x for x in product(range(-m,m+1),repeat=3)
                if free or norm2(x)<=m*m]
    def key(x):
        return tuple(sorted(map(abs,x)))
    keys = sorted(set(map(key,vertices)))
    mult = [sum(key(x)==p for x in vertices) for p in keys]
    rows = []
    for p in keys:
        a = [0]*len(keys)
        for q in adjacent(p):
            if key(q) in keys:
                a[keys.index(key(q))] -= 1
            elif free:
                continue
            a[keys.index(p)] += 1
        rows.append(a+[int(norm2(p)==0)-Q(int(free),len(vertices))])
    if free:
        rows[-1] = mult+[0]
    sol = solve(rows)
    if free:
        n = 2*m+1
        sums = [2-2*cos(2*pi*j/n) for j in range(-m,m+1)]
        g = fsum(1/(i+j+k) for i,j,k in product(sums,repeat=3) if i+j+k)/n**3
        assert abs(float(sol[0])-g)<4.e-15
        assert sum(a*b for a,b in zip(mult,sol))==0
    else:
        assert min(sol)>0
    if table:
        return {x:sol[keys.index(key(x))] for x in vertices}
    return sol[0]


def flow(sink):
    """Construct an actual acyclic decomposition on the free 3-cube."""
    z = (0,0,0)
    vertices = list(product((-1,0,1),repeat=3))
    rhs = {x: int(x==z)-(Q(1,len(vertices)) if sink is None else int(x==sink))
           for x in vertices}
    assert sum(rhs.values())==0
    a=[]
    for i,p in enumerate(vertices):
        row = [0]*len(vertices)
        for q in adjacent(p):
            if q in rhs:
                row[i]+=1
                row[vertices.index(q)]-=1
        a.append(row+[rhs[p]])
    a[-1] = [1]*len(vertices)+[0]
    v = dict(zip(vertices,solve(a)))
    edges = {(x,y):v[x]-v[y] for x in vertices for y in adjacent(x)
             if y in v and v[x]>v[y]}
    energy = sum(x*x for x in edges.values())
    assert energy==sum(rhs[x]*v[x] for x in vertices)
    assert sink is not None or energy==origin(1,True)
    for p in vertices:
        assert sum(t for (x,y),t in edges.items() if x==p)-sum(
            t for (x,y),t in edges.items() if y==p)==rhs[p]
    # Decompose into paths without using the linear-system solver again.
    mass={z:Q(1)}
    stopped={x:Q(0) for x in vertices}
    counts={e:Q(0) for e in edges}
    for p in sorted(vertices,key=v.get,reverse=True):
        stopped[p]=Q(1,len(vertices)) if sink is None else int(p==sink)
        rem=mass.get(p,Q(0))-stopped[p]
        dest=[(y,u) for (x,y),u in edges.items() if x==p]
        assert rem==sum(u for y,u in dest)
        for y,u in dest:
            q=rem*u/sum(t for _,t in dest)
            counts[p,y]+=q
            mass[y]=mass.get(y,0)+q
    assert counts==edges and sum(stopped.values())==1
    return energy


def grids():
    free=[origin(m,True) for m in range(1,5)]
    ball=[origin(m,False) for m in range(1,5)]
    assert ball[0]==Q(1,5)
    assert all(a<b for a,b in zip(ball,ball[1:]))
    assert flow(None)==free[0]
    for target in [(1,0,0),(1,1,0),(1,1,1),(-1,1,0)]:
        r=flow(target)
        assert r>0 and all(flow(p)==r for p in set(permutations(target)))
    print("Green diagonals, Fourier normalization and free current decomposition checked")


def matmul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)


def adj(a):
    return tuple(tuple(x.conjugate() for x in r) for r in zip(*a))


def casimir():
    # Gaussian integers. The operations below involve only small integers;
    # every intermediate real and imaginary part is exactly representable.
    basis = (((0,1j),(1j,0)),((0,1),(-1,0)),((1j,0),(0,-1j)))
    ident=((1,0),(0,1))
    for a in basis:
        assert matmul(a,adj(a))==ident
    for b,ev in zip((ident,)+basis,(3,-1,-1,-1)):
        y=[matmul(a,matmul(b,adj(a))) for a in basis]
        for i,j in product(range(2),repeat=2):
            assert sum(q[i][j] for q in y)==ev*b[i][j]
    # On coincident endpoints the mixed sign must remove the scalar cost.
    for g,c in [(Q(1,4),Q(1,4)),(Q(1,4),Q(1,12)),(Q(1,4),0)]:
        assert min(3*g-c*ev for ev in (-1,3))==3*(g-c)
    print("Two-site tensor Laplacian on the scalar and adjoint SU(2) sectors checked")


def bessel(n,x,terms):
    """Positive Bessel series with a geometric upper remainder."""
    term=Q((x//2)**n,factorial(n))
    s=term
    for k in range(1,terms+1):
        term*=Q(x*x,4*k*(k+n))
        s+=term
    ratio=Q(x*x,4*(terms+1)*(terms+1+n))
    assert ratio<1
    return s,s+term*ratio/(1-ratio)


def scores():
    # On SU(2) the Fourier coefficient of exp(x Re tr U /2)
    # normalized to mass one is I_{j+1}(x)/I_1(x).
    count=0
    for beta in (1,2,5,16,32):
        x=6*beta
        z,zup=bessel(1,x,x+36)
        for j in (1,2,3,8,17):
            lo,hi=bessel(j+1,x,x+36)
            cas=j*(j+2)
            assert 0<lo/zup<=hi/z<1
            assert (hi/z)**2*(1+Q(cas,x))<=1
            count+=1
    print(count,"conditional SU(2) Fourier bounds checked with rational series tails")


def add(x,y):
    return tuple(u+v for u,v in zip(x,y))


def neg(x):
    return tuple(-u for u in x)


O = (0,0,0)
directions = list(adjacent(O))


def height(x):
    return sum(map(abs,x))


def stopped_paths(r):
    """Finite Dirichlet surrogate. Use full interior levels through 2r."""
    G=origin(2*r+1,False,table=True)
    paths=[((O,),Q(1))]
    out=[]
    turn_cases=0
    for level in range(2*r+1):
        assert sum(t for p,t in paths)==1
        mass={}
        for path,t in paths:
            x=path[-1]
            assert height(x)==level
            if level:
                edge=path[-2:]
                mass[edge]=mass.get(edge,0)+t
            if level>=r:
                out.append((path,t/(r+1)))
        for (a,b),t in mass.items():
            assert G[a]-G[b]==t
        if level==2*r:
            break
        new=[]
        for path,t in paths:
            x=path[-1]
            if not level:
                for u in directions:
                    assert G[O]-G[u]==Q(1,6)
                    new.append((path+(u,),Q(1,6)))
                continue
            p={v:G[add(x,neg(v))]-G[x] for v in directions
               if height(add(x,neg(v)))<level}
            q={v:G[x]-G[add(x,v)] for v in directions
               if height(add(x,v))>level}
            assert min(p.values())>0 and min(q.values())>0
            assert sum(p.values())==sum(q.values())
            left={v:q[v]-min(q[v],p.get(v,0)) for v in q}
            total=sum(left.values())
            d=add(x,neg(path[-2]))
            keep=min(1,q[d]/p[d])
            new.append((path+(add(x,d),),t*keep))
            if keep<1:
                turn_cases+=1
                assert left[d]==0 and total>0
                for v,k in left.items():
                    if k:
                        new.append((path+(add(x,v),),t*(1-keep)*k/total))
        paths=new
    assert sum(t for p,t in out)==1 and turn_cases
    return out,G


def coords(a,b):
    seq=[a]
    for i in range(3):
        while seq[-1][i]!=b[i]:
            y=list(seq[-1])
            y[i]+=1 if b[i]>y[i] else -1
            seq.append(tuple(y))
    return tuple(seq)


def charge_paths():
    paths,G=stopped_paths(2)
    assert all(2<=len(p)-1<=4 for p,_ in paths)
    for z in [(1,0,0),(2,0,0),(1,1,0)]:
        current={}
        unsigned={}
        repeats=0
        for p,t in paths:
            y=p[-1]
            full=p+coords(y,add(y,z))[1:]+tuple(add(x,z) for x in p[-2::-1])
            assert full[0]==O and full[-1]==z
            seen={}
            for x,w in zip(full,full[1:]):
                assert height(add(x,neg(w)))==1
                edge=min(x,w),max(x,w)
                seen[edge]=seen.get(edge,0)+1
                current[edge]=current.get(edge,0)+(t if w>x else -t)
                unsigned[edge]=unsigned.get(edge,0)+t
            assert max(seen.values())<=3
            repeats+=int(max(seen.values())>1)
        assert repeats
        div={}
        for (x,y),v in current.items():
            div[x]=div.get(x,0)+v
            div[y]=div.get(y,0)-v
        assert {x:v for x,v in div.items() if v}=={O:Q(1),z:Q(-1)}
        assert sum(v*v for v in current.values())<sum(v*v for v in unsigned.values())
        # Summation by parts for a potential unrelated to the path generator.
        f=lambda x:norm2(x)**2+7*x[0]-x[2]
        assert sum(t*(f(x)-f(y)) for (x,y),t in current.items())==f(O)-f(z)
    print(len(paths),"stopped outward paths with matched currents and three signed charge tests")


def qq(a,b):
    x,y,z,w=a
    t,u,v,s=b
    return (x*t-y*u-z*v-w*s, x*u+y*t+z*s-w*v,
            x*v-y*s+z*t+w*u, x*s+y*v-z*u+w*t)


def qconj(a):
    return a[:1]+neg(a[1:])


def qscale(t,a):
    return tuple(t*x for x in a)


def qdiff(a,b):
    return add(a,neg(b))


def qsum(seq):
    a=(0,0,0,0)
    for b in seq:
        a=add(a,b)
    return a


def qprod(seq):
    a=(1,0,0,0)
    for b in seq:
        a=qq(a,b)
    return a


def qtests():
    one=(1,0,0,0)
    i,j=(0,1,0,0),(0,0,1,0)
    scales=[one,i,j,(Q(3,5),0,0,Q(4,5)),(Q(1,2),)*4]
    count=0
    for X,Y,A,P in product([i,j,add(i,j)],[j,i,qscale(3,i)],scales,scales):
        V=qprod([A,Y,qconj(A)])
        diff=qdiff(X,V)
        comm=qdiff(qq(X,V),qq(V,X))
        Hess=qsum([qq(X,X),qscale(-2,qq(X,V)),qq(V,V)])
        signed=-qq(Hess,P)[0]
        assert signed==norm2(diff)*P[0]+qq(comm,qdiff(P,one))[0]
        assert qq(comm,qdiff(P,one))[0]**2<=norm2(comm)*norm2(qdiff(P,one))
        count+=1
    # Lift quaternion contractions to two random unitaries per edge.
    # Two squares have a common edge traversed with opposite signs.
    q=[i,j,scales[3],scales[4],i,scales[4],j]
    means=[Q(k+1,9) for k in range(7)]
    def traces(u):
        a,b,c,d,e,f,g=u
        left=qprod([a,b,c,d])
        right=qprod([qconj(b),e,f,g])
        large=qprod([a,e,f,g,c,d])
        return left,right,large
    av=[(0,0,0,0)]*3
    naive=Q(0)
    for signs in product([-1,1],repeat=7):
        u=[qscale(s,x) for s,x in zip(signs,q)]
        weight=Q(1)
        for s,p in zip(signs,means):
            weight*= (1+s*p)/2
        left,right,large=traces(u)
        a,b=u[:2]
        based=qprod([a,b,right,qconj(b),qconj(a)])
        assert qq(based,left)==large
        assert norm2(qdiff(large,one))<=2*(norm2(qdiff(left,one))+norm2(qdiff(right,one)))
        av=[add(v,qscale(weight,x)) for v,x in zip(av,[left,right,large])]
        naive+=weight*qq(b,qconj(b))[0]
    assert tuple(av)==traces([qscale(p,x) for p,x in zip(means,q)])
    assert naive==1 and naive!=means[1]**2
    print(count,"noncommuting bond Hessians and all 128 two-cell sign lifts checked")


def exponents():
    # Exponent pairs for beta and its logarithm, indexed lexicographically.
    M=Q(1,2),-6
    R=Q(1,4),-2
    def scale(n,t):
        return tuple(n*x for x in t)
    def prod(*xs):
        return tuple(sum(z) for z in zip(*xs))
    assert prod((-Q(3,2),4),scale(3,M))==(0,-14)
    assert prod((-1,1),scale(3,R))==(-Q(1,4),-5)
    e=(-Q(1,2),20)
    assert max(scale(-1,M),prod((-1,8),M),(-Q(1,2),5))<=e
    for delta in [Q(1,16),Q(1,6),Q(2499,10000)]:
        assert max(2*delta+e[0],delta-R[0],delta-Q(1,4))<0
    for k in range(1,13):
        # Exact number of square-root updates, after rescaling by the fixed point.
        x=2500**(2**k)
        for j in range(k):
            y=2500**(2**(k-1-j))
            assert x==y*y and x>2500
            x=y
        assert x==2500
    for a in [Q(1,2),Q(1,5),Q(1,7),Q(1,10000)]:
        assert (1-1/(1+a))/a==1/(1+a)
        assert (1/(1-a)-1)/a==1/(1-a)
    print("Gauge, covariance, induction, path-time and Coulomb scales checked")


if __name__=="__main__":
    grids()
    charge_paths()
    qtests()
    casimir()
    scores()
    exponents()
