"""Reproducible finite controls for Local observables on low Wilson transfer levels.
No probabilistic, field-theoretic or continuum conclusion is computed here.
"""
from fractions import Fraction as Q
from itertools import product
from math import cos, sin, sqrt, exp, expm1
from random import Random


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def mul(a,b):
    w,x,y,z=a
    p,q,r,s=b
    return (w*p-x*q-y*r-z*s, w*q+x*p+y*s-z*r,
            w*r-x*s+y*p+z*q, w*s+x*r-y*q+z*p)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(x):
    return tuple(-v for v in x)


def scaled(a,x):
    return tuple(a*v for v in x)


def norm(x):
    return sqrt(dot(x,x))


def group(x):
    t=norm(x)
    return (cos(t),*scaled(sin(t)/t,x)) if t else (1.,0.,0.,0.)


def packed(x):
    from math import atan2
    t=norm(x[1:])
    return scaled(atan2(t,x[0])/t,x[1:]) if t else (0.,0.,0.)


def step(x,i):
    return (*x[:i],x[i]+1,*x[i+1:])


def su2_forest():
    """Use the actual lexicographic spacetime tree on a cube of 3^4 vertices."""
    rng=Random(16122026)
    verts=list(product(range(3),repeat=4))
    slots=[(x,i) for x in verts for i in range(4) if x[i]<2]
    axes=(1,2,3,0)
    root=(0,0,0,0)
    paths={}
    for v in verts:
        x=root
        p=[]
        for i in axes:
            for _ in range(v[i]):
                p.append((x,i))
                x=step(x,i)
        paths[v]=p
    tree={e for p in paths.values() for e in p}
    obs=[e for e in slots if e not in tree]
    assert len(tree)==len(verts)-1 and all(i for _,i in obs)
    assert len(obs)==136
    choices=0
    wrong=0
    total_error=[]
    linear_action=[]
    for _ in range(5):
        # Independent data on tree and observed nontree loop slots.
        raw={e:tuple(rng.uniform(-1,1) for _ in range(3)) for e in slots}
        for v,i in tree:
            if i==0:
                raw[(v,i)]=(0.,0.,0.)
        # Set the vertical forest edges equal to the identity.
        linpath={v:add((0.,0.,0.),*(raw[e] for e in p)) for v,p in paths.items()}
        lin={e:raw[e] for e in tree}
        for x,i in obs:
            lin[(x,i)]=add(neg(linpath[x]),raw[(x,i)],linpath[step(x,i)])
        linear=sum(.5*dot(c,c) for x,i in slots for j in range(i+1,4)
                   if x[j]<2 for c in [add(lin[(x,i)],lin[(step(x,i),j)],
                                       neg(lin[(step(x,j),i)]),neg(lin[(x,j)]))])
        restorations=[]
        actions=[]
        for scale in [2.**(-k) for k in (8,9,10,11)]:
            prods={}
            for v in verts:
                h=(1.,0.,0.,0.)
                for e in paths[v]:
                    h=mul(h,group(scaled(scale,raw[e])))
                prods[v]=h
            U={e:group(scaled(scale,raw[e])) for e in tree}
            err=0.
            for e in obs:
                x,i=e
                y=step(x,i)
                target=group(scaled(scale,raw[e]))
                U[e]=mul(mul(inv(prods[x]),target),prods[y])
                check=mul(mul(prods[x],U[e]),inv(prods[y]))
                assert norm(add(check,neg(target)))<2e-14
                restored=scaled(1/scale,packed(U[e]))
                err+=norm(add(restored,neg(lin[e])))**2
                false=mul(mul(prods[x],target),prods[y])
                false_loop=mul(mul(prods[x],false),inv(prods[y]))
                wrong+=norm(add(false_loop,neg(target)))>1e-8
                choices+=1
            restorations.append(sqrt(err))
            action=0.
            for x,i in slots:
                for j in range(i+1,4):
                    if x[j]==2:
                        continue
                    p=mul(mul(U[(x,i)],U[(step(x,i),j)]),
                          mul(inv(U[(step(x,j),i)]),inv(U[(x,j)])))
                    c=add(p,(-1.,0.,0.,0.))
                    action+=.5*dot(c,c)/scale**2
            actions.append(abs(action-linear))
        total_error.append(restorations[-2]/restorations[-1])
        linear_action.append(actions[-2]/actions[-1])
    assert wrong>choices//2
    assert all(1.98<x<2.02 for x in total_error)
    assert all(1.7<x<2.3 for x in linear_action)
    print(f"{choices} SU(2) restorations, {wrong} wrong inverse signs detected")
    print(f"halving ratios for scaled link error {min(total_error):.5f}--{max(total_error):.5f}")
    print(f"halving ratios for scaled action error {min(linear_action):.5f}--{max(linear_action):.5f}")


def matmul(A,B):
    return [[dot(row,col) for col in zip(*B)] for row in A]


def tracepower(A,k):
    B=A
    for _ in range(k-1):
        B=matmul(B,A)
    return sum(B[i][i] for i in range(len(B)))


def mark_trace():
    # A reversible finite kernel with ordered, asymmetric two-step marks.
    P=[[Q(3,4),Q(1,4)],[Q(1,4),Q(3,4)]]
    cases=bad=0
    for code in (2,3,7,9,14):
        def allowed(x,y,z):
            return bool(code & (1 << (2*x+z))) and y==x
        K=[[sum(P[x][y]*P[y][z] for y in (0,1) if allowed(x,y,z))
            for z in (0,1)] for x in (0,1)]
        for k in (2,3):
            total=Q(0)
            for path in product(range(2),repeat=4*k):
                path=path+(path[0],)
                if any(not (allowed(*path[4*j:4*j+3]) and
                            allowed(*path[4*j+2:4*j+5][::-1])) for j in range(k)):
                    continue
                term=Q(1)
                for i in range(4*k):
                    term*=P[path[i]][path[i+1]]
                total+=term
            assert total==tracepower(matmul(K,list(zip(*K))),k)
            bad+=total!=tracepower(K,2*k)
            cases+=1
    assert bad>=4
    print(f"{cases} exact marked cyclic traces, {bad} unreflected powers rejected")


def likelihood():
    # Haar averaging kills every vector in the adjoint SU(2) action.
    # The four diagonal half-turns already realize that cancellation.
    signs=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
    x=(.1,.2,.3)
    axes=[tuple(a*b for a,b in zip(t,x)) for t in signs]
    assert all(v==0 for v in add(*axes))
    # Integral of two normal-shift likelihoods is exp(dot(h,k)).
    for rate,high in ((1.,False),(0.5,True)):
        vals=[]
        for t in (.25,.125,.0625):
            shifts=axes if not high else axes[:1]
            vals.append(sqrt(sum(expm1(t*t*dot(x,y)) for x in shifts for y in shifts)
                             /len(shifts)**2))
        ratio=vals[-2]/vals[-1]
        assert abs(ratio-4**rate)<.012
        print(f"normal likelihood discrepancy ratio ({len(shifts)} rotations) {ratio:.5f}")


def scales():
    # Write every power as a power of L^(1/32).
    checks={
        "Taylor remainder": 4*32+3*2+15*32-24*32,
        "mean of loops": 3*2-24,
        "averaged mean": 2*(3*2-24),
        "moderate chart": 2+1,
        "adverse density": 6*2+2,
        "rectangle saving": 16
    }
    assert checks["Taylor remainder"]<-4*32
    assert checks["mean of loops"]<-16
    assert checks["averaged mean"]<-32
    assert checks["moderate chart"]<4
    assert checks["adverse density"]<checks["rectangle saving"]
    # Raising 1/16 to 3/32 with the same other exponents would fail.
    assert 6*3+2>checks["rectangle saving"]
    print("integer scale inequalities verified and oversized patch rejected")


def nested_curls():
    """Projection on two adjacent four-dimensional cubes inside a larger one."""
    def box(start,b):
        sites=list(product(*(range(j,j+b+1) for j in start)))
        edges=[(x,i) for x in sites for i in range(4)
               if x[i]<start[i]+b and
               all(start[j]<x[j]<start[j]+b for j in range(4) if j!=i)]
        idx={u:j for j,u in enumerate(edges)}
        faces={}
        for x in sites:
            for i in range(4):
                for j in range(i+1,4):
                    if x[i]==start[i]+b or x[j]==start[j]+b:
                        continue
                    face=(((x,i),1),((step(x,i),j),1),
                          ((step(x,j),i),-1),((x,j),-1))
                    terms=[(idx[e],s) for e,s in face if e in idx]
                    if terms:
                        faces[(x,i,j)]=terms
        div=[]
        for x in sites:
            if not all(start[i]<x[i]<start[i]+b for i in range(4)):
                continue
            row=[]
            for i in range(4):
                y=list(x)
                y[i]-=1
                row.extend(((idx[(tuple(y),i)],1),(idx[(x,i)],-1)))
            div.append(row)
        dim=len(edges)
        terms=list(faces.values())+div

        def apply(v):
            # D*D+d d* with zero tangential data.
            w=[0.]*dim
            for row in terms:
                val=sum(s*v[i] for i,s in row)
                for i,s in row:
                    w[i]+=s*val
            return w

        def project(w):
            rhs=[0.]*dim
            for g,t in w.items():
                for i,s in faces.get(g,()):
                    rhs[i]+=s*t
            x=[0.]*dim
            p=rhs[:]
            res=rhs[:]
            for _ in range(dim+1):
                rr=dot(res,res)
                if rr<1e-26:
                    break
                v=apply(p)
                step_size=rr/dot(v,p)
                x=add(x,scaled(step_size,p))
                res=add(res,scaled(-step_size,v))
                p=add(res,scaled(dot(res,res)/rr,p))
            assert norm(add(apply(x),neg(rhs)))<2e-12
            return {g:sum(s*x[i] for i,s in terms) for g,terms in faces.items()}
        return project

    outer=box((0,0,0,0),4)
    projectors=[box((j,1,1,1),2) for j in (0,2)]
    stats=[]
    def ip(a,b):
        return sum(v*b.get(f,0.) for f,v in a.items())
    for a in (1,2):
        for b in range(a+1,4):
            for phase in (1,2):
                ent=[]
                for j,p in enumerate(projectors):
                    pos=[1+2*j,2,2,2]
                    pos[a]=phase
                    f=(tuple(pos),a,b)
                    x=outer({f:1.})
                    y=p({f:1.})
                    h={g:t-y.get(g,0.) for g,t in x.items()}
                    assert abs(ip(x,y)-ip(y,y))<1e-12
                    assert abs(ip(h,h)+ip(y,y)-ip(x,x))<1e-12
                    assert ip(h,h)>1e-5
                    assert ip(y,y)>1e-5
                    ent.append((x,y,h))
                (x1,y1,h1),(x2,y2,h2)=ent
                assert ip(y1,y2)==0
                assert abs(ip(h1,h2)-ip(x1,x2))<1e-12
                stats.append(ip(h1,h2))
    assert any(abs(v)>1e-5 for v in stats)
    print(f"{2*len(stats)} nested curl covariance checks, "
          f"maximum adjacent residual covariance {max(map(abs,stats)):.7g}")


def packet():
    """Midpoint quadrature for the spectral symbol. Values test size, not limits."""
    from math import pi, sinh, asinh
    def grid(n,N):
        z=[]
        for l in range(N):
            u=(l+.5)*pi/N
            q=4*sin(u/2)**2
            w=(sin(n*u/2)**2/(n*sin(u/2)**2))**2
            z.append((q,w))
        v=k1=k2=0.
        for q,a in z:
            for r,b in z:
                w=(q+r)*a*b
                for s,c in z:
                    angle=2*asinh(sqrt(q+r+s)/2)
                    t=w*c/(2*sinh(angle))
                    lag=exp(-2*n*angle)
                    v+=t
                    k1+=t*lag
                    k2+=t*lag**2
        den=N**3*n**2
        return v/den, k1*16/den,k2*256/den
    for n in (1,2,4):
        a=grid(n,32)
        b=grid(n,64)
        assert all(0<v<2 for v in b)
        assert abs(b[2]-a[2])<.0004
        if n==1:
            # Richardson extrapolation of the integrated time symbol.
            # The first mesh cells at the origin contribute order N^(-4).
            assert abs(b[0]-.5)<abs(a[0]-.5)/10
            rv=(16*b[0]-a[0])/15
            assert abs(rv-.5)<1e-11
            print(f"one-plaquette quadrature error {b[0]-.5:.4g}, "
                  f"extrapolated error {rv-.5:.4g}")
        print(f"width {n} variance {b[0]:.7g}, scaled covariances at lags 2n and 4n "
              f"{b[1]:.7g} {b[2]:.7g}")


def groups():
    for n in (2,4,6,10):
        # Inner slab width two in units of L and outer side 8n.
        period=32*n
        points=[2*i+1 for i in range(16*n)]
        grouped=[points[j:j+n] for j in range(0,len(points),n)]
        assert len(grouped)==16
        for c in range(8):
            centers=[]
            for g in grouped[c::8]:
                center=(g[0]+g[-1])//2
                assert all(abs(x-center)+1<=2*n for x in g)
                centers.append(center)
            assert set((centers[j]-centers[j-1])%period for j in range(2))=={16*n}
            assert 16*n-8*n==8*n
    assert Q(31,2)-9-(6+Q(1,16))==Q(7,16)
    print("32 cyclic color checks and the 7/16 power margin verified")




if __name__=="__main__":
    su2_forest()
    mark_trace()
    likelihood()
    scales()
    nested_curls()
    packet()
    groups()
