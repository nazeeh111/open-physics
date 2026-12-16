#!/usr/bin/env python3
"""Finite controls for Wilson transfer operators after a central quotient.

All lattice and matrix calculations use integers or exact fractions.
Only the trace-region grids use floating point.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import cos, sin, pi, prod
from random import Random


def one_slab(q, offset, strength):
    # A spatial ring of two edges, one time step. Interior lifts are the
    # two temporal signs. The offset specifies the preferred curvature.
    labels = list(product(range(q), repeat=2))
    n = len(labels)
    def mass(x,y,t):
        diff = [(x[i]-y[i]+t[1-i]-t[i]-offset[i]) % q for i in range(2)]
        return strength**diff.count(0), int(not any(diff))
    M = [[0]*n for _ in range(n)]
    good = [[0]*n for _ in range(n)]
    for i,x in enumerate(labels):
        for j,y in enumerate(labels):
            for t in labels:
                w, ok = mass(x,y,t)
                M[i][j] += w
                good[i][j] += ok*w
                if ok:
                    assert (sum(x)-sum(y)-sum(offset)) % q == 0
    c = sum(map(sum,M))
    cg = sum(map(sum,good))
    # The one-dimensional spatial fundamental cycle gives q classes.
    row = [sum(r) for r in good]
    col = [sum(r) for r in zip(*good)]
    neutral = [[row[i]*col[j] for j in range(n)] for i in range(n)]
    colored = [[q*neutral[i][j] if good[i][j] else 0
                for j in range(n)] for i in range(n)]
    for i,j in product(range(n),repeat=2):
        assert colored[i][j] == cg*good[i][j] <= c*M[i][j]
        # Verify neutral averaging of one endpoint over spatial cuts.
        assert sum(colored[i][(j+shift*q)%n] for shift in range(q)) == q*neutral[i][j]
    assert len(set(tuple(r) for r in colored)) == q
    assert sum(map(sum,colored)) == cg**2
    return M,good,c,neutral,colored


def closure():
    cases=0
    for q in (2,3,4):
        n = q*q
        for shift,strength in product(range(q),(2,5,11)):
            X = one_slab(q,(shift,1),strength)
            Y = one_slab(q,(0,shift),strength+1)
            # Haar average on joined slabs has n^5 terms, including one
            # lift of the shared slice, compared with n^3 per free slab.
            def join(A,B):
                col = [sum(x) for x in zip(*A[1])]
                row = [sum(x) for x in B[1]]
                return F(sum(a*b for a,b in zip(row,col)),n**5)
            def trace(A,B):
                return F(sum(A[3][i][j]*B[3][j][i]
                             for i,j in product(range(n),repeat=2)),
                         n**4*A[2]*B[2])
            projected = join(X,Y)*join(Y,X)/(F(X[2],n**3)*F(Y[2],n**3))
            assert trace(X,Y) == projected
            assert trace(X,Y) != projected/n**2  # omit the shared-lift factor
            cases+=1
    print("two-edge conditional matrices and normalized gluing",cases)


def shift(x,i,t,N):
    y = list(x)
    y[i] = (y[i]+t) % N if i<3 else y[i]+t
    return tuple(y)


def geom(p):
    x,i,j = p
    return tuple(2*v+int(k in (i,j)) for k,v in enumerate(x))


def dist(x,y,N):
    return max([min(abs(x[i]-y[i]),2*N-abs(x[i]-y[i])) for i in range(3)]+[abs(x[3]-y[3])])


def cob(a,b,q,sign=1):
    return {x:y for x in a.keys()|b.keys()
            if (y:= (a.get(x,0)+sign*b.get(x,0))%q)}


def dr(a,N,L,q):
    # Accumulate oriented incidence of each positive edge.
    out = {}
    for (x,i),v in a.items():
        for j in range(4):
            if i==j:
                continue
            h = 1 if i<j else -1
            for t,val in ((0,h*v),(-1,-h*v)):
                base = shift(x,j,t,N)
                if base[3]<0 or base[3]+int(max(i,j)==3)>L:
                    continue
                key = (base,min(i,j),max(i,j))
                out[key] = (out.get(key,0)+val)%q
    return {p:v for p,v in out.items() if v}


def components(field,N):
    points = {p:geom(p) for p in field}
    remaining = set(field)
    while remaining:
        chosen = {remaining.pop()}
        frontier = set(chosen)
        while frontier:
            x=frontier.pop()
            adj = {y for y in remaining if dist(points[x],points[y],N)<=4}
            remaining -= adj
            chosen |= adj
            frontier |= adj
        yield {z:field[z] for z in chosen}


def primitive(alpha,N,L,q,forward):
    # Ascending spatial axes, time last. The time-first face has opposite sign.
    out = {}
    for (x,i,j),v in alpha.items():
        if j!=3:
            continue
        interval = range(x[3]+1,L+1) if forward else range(x[3]+1)
        for t in interval:
            e = (x[:3]+(t,),i)
            out[e]=(out.get(e,0)+(-v if forward else v))%q
    out = {e:v for e,v in out.items() if v}
    assert dr(out,N,L,q) == alpha
    return out


def boundary(a,t):
    return {((x[:3],i)):v for (x,i),v in a.items() if x[3]==t and i<3}


def periods(a,N,q):
    return tuple(sum(a.get((tuple(j*int(k==i) for k in range(3)),i),0)
                     for j in range(N))%q for i in range(3))


def gauge_adjustment(d,N,L,q):
    # d is an exact one-cochain on the final spatial torus.
    phi = {(0,0,0):0}
    todo = list(phi)
    while todo:
        x = todo.pop()
        for i in range(3):
            y = shift(x,i,1,N)
            k = (phi[x]+d.get((x,i),0))%q
            if y in phi:
                assert phi[y]==k
            else:
                phi[y]=k
                todo.append(y)
    out = {(x+(L,),i):v for (x,i),v in d.items()}
    for x,v in phi.items():
        if v:
            out[(x+(L-1,),3)] = v
    assert not dr(out,N,L,q)
    return out


def compare(r,N,L,q):
    alpha=dr(r,N,L,q)
    total,sel={},{}
    for comp in components(alpha,N):
        touched = {x[3] for (x,i,j) in comp if j!=3}
        assert not (0 in touched and L in touched)
        b = primitive(comp,N,L,q,0 not in touched)
        total = cob(total,b,q)
        if L in touched:
            sel = cob(sel,b,q)
    flat=cob(r,total,q,-1)
    assert not dr(flat,N,L,q)
    h=periods(boundary(flat,0),N,q)
    assert h==periods(boundary(flat,L),N,q)
    if any(h):
        return h,None
    fix=gauge_adjustment(cob(boundary(r,L),boundary(sel,L),q,-1),N,L,q)
    s=cob(sel,fix,q)
    assert not boundary(s,0) and boundary(s,L)==boundary(r,L)
    return h,s


def classes():
    N,L=7,12
    rng=Random(230108)
    tests=0
    for q in (2,3,4):
        def field(h):
            r={}
            for i in range(3):
                if h[i]:
                    for t,u,v in product(range(L+1),range(N),range(N)):
                        x=[u,v,t]
                        x.insert(i,N-1)
                        r[tuple(x),i]=h[i]
            for t in (0,L//2,L):
                for i in range(3):
                    x=tuple(rng.choice((0,1,N-1)) for _ in range(3))+(t,)
                    r=cob(r,{(x,i):rng.randrange(1,q)},q)
            # Include a vertex shift and a temporal edge near the middle.
            v=(1,2,1)
            grad={}
            for i in range(3):
                grad[(v,i)]=q-1
                grad[(shift(v,i,-1,N),i)]=1
            r=cob(r,gauge_adjustment(grad,N,L,q),q)
            return cob(r,{((0,0,0,L//2+1),3):1},q)
        for t in range(3):
            a=field((0,0,0))
            b=field((0,0,0))
            expected=tuple(rng.randrange(q) for _ in range(3))
            c=field(expected)
            diff=cob(b,a,q,-1)
            zero,s=compare(diff,N,L,q)
            assert zero==(0,0,0)
            assert compare(cob(c,b,q,-1),N,L,q)[0] == expected
            assert compare(cob(c,a,q,-1),N,L,q)[0] == expected
            A,B=cob(a,s,q),cob(b,s,q,-1)
            assert boundary(A,L)==boundary(b,L) and boundary(B,L)==boundary(a,L)
            p1,p2,p3,p4=[dr(x,N,L,q) for x in (a,b,A,B)]
            for p in p1.keys()|p2.keys()|p3.keys()|p4.keys():
                assert sorted((p1.get(p,0),p2.get(p,0)))==sorted((p3.get(p,0),p4.get(p,0)))
            _,ss=compare(cob(B,A,q,-1),N,L,q)
            assert cob(A,ss,q)==a and cob(B,ss,q,-1)==b
            tests+=1
    print("three-period additivity and literal boundary exchanges",tests)


def star_shell():
    for d in (3,4):
        labels = [(i,t) for i in range(1,d) for t in (-1,1)]
        shell=set()
        star={tuple([1]+[s if i==j else 0 for j in range(1,d)]) for i,s in labels}
        for (i,s),(j,t) in combinations(labels,2):
            if i==j:
                continue
            center=[1]+[s if i==k else (t if j==k else 0) for k in range(1,d)]
            cube=set()
            for k in (0,i,j):
                for v in (-1,1):
                    x=list(center)
                    x[k]+=v
                    cube.add(tuple(x))
            assert len(cube&star)==2
            assert not (cube-star)&shell
            shell |= (cube-star)
        assert len(shell)==(16 if d==3 else 48)
    # Check all possible equality surfaces for a four-face spatial dual
    # one-cycle in the ambient 3D grid.
    directions=[tuple(s*int(i==j) for i in range(3))
                for j in range(3) for s in (-1,1)]
    n=0
    for walk in product(directions,repeat=4):
        p=(0,0,0)
        seen=set()
        for e in walk:
            seen.add(p)
            p=tuple(a+b for a,b in zip(p,e))
        if p==(0,0,0) and len(seen)==4:
            n+=1
            extent=sorted(max(a)-min(a) for a in zip(*seen))
            assert extent==[0,1,1]
    assert n==24
    print("spatial and spacetime exterior faces, rooted dual squares",16,48,n)


def slopes():
    # Outward bounds pi<22/7, sqrt(5)<2237/1000 and pi>3.
    def lower(n):
        return F(11*n*n,12)/F(22,7)**2
    assert F(22,9)<3
    assert lower(3)*5>4 and lower(3)*F(49,12)>3
    assert lower(4)*3>4 and lower(4)*F(11,4)>4
    assert F(2237,1000)**2>5
    min5=lower(5)*5*(5-F(2237,1000))/8
    assert min5>4
    assert F(33,4)/F(22,7)**2>F(4,5)
    print("rank-five lower bound",min5,"positive slack",min5-4)


def trace_region():
    count=0
    for n,N in ((3,91),(4,21)):
        for r in product(range(N),repeat=n-1):
            phase=[2*pi*j/N for j in r]
            phase.append(pi-sum(phase))
            x=sum(map(cos,phase))/n
            y=sum(map(sin,phase))/n
            if n==3:
                assert x<=1/3+2*y*y/9+1.e-12
            else:
                assert x*x-y*y<=.25+1.e-12
            count+=1
    print("determinant-minus-one trace grids",count)


if __name__ == "__main__":
    closure()
    classes()
    star_shell()
    slopes()
    trace_region()
