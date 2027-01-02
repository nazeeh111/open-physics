"""Integer checks for paper/grid.tex. Run with python3 -B experiments/grid.py."""
from collections import Counter
from itertools import product, combinations
from random import Random

rng = Random(1975)


def coefficients(r, m, x, y):
    M = 2*r**3
    B = M-4
    def axis(t,p):
        g=0
        power=1
        out=[]
        for j in range(m):
            t,d=divmod(t,M)
            if p-1<=d<=p+2:
                out.append(g if d in (p,p+2) else power-g)
                g=power*(p-1)
            else:
                out.append(power)
                g+=power*(d if d<p-1 else d-4)
            power*=B
        return out
    return tuple(map(min,axis(x,r+1),axis(y,r*r+1)))


def test_ordering(r,m,coordinates):
    M = 2*r**3
    B = M-4
    assert B>=r**3
    worst = 0
    total = 0
    for x,y in coordinates:
        c = coefficients(r,m,x,y)
        total +=1
        assert 0 <= min(c) and (r-1)*sum(c) < M**m
        for axis in range(2):
            right = coefficients(r,m,x+(axis==0),y+(axis==1))
            assert sum(abs(v-w) for v,w in zip(c,right))<=1
            t = (x,y)[axis]
            p = (r+1,r*r+1)[axis]
            j = 0
            while j<m and t%M==0:
                t//=M
                j+=1
            if j<m and t%M in (p,p+2):
                assert c[j]==0
        if r**m<=256:
            counts = Counter(sum(i*w for i,w in zip(a,c)) for a in product(range(r),repeat=m))
            worst = max(worst,max(counts.values()))
            assert worst<=r*r
        else:
            units = set()
            exc = 0
            for j,v in enumerate(c):
                d,h=v,0
                if not d:
                    exc+=1
                    continue
                while d%B==0:
                    d//=B
                    h+=1
                u=min(d%B,B-(d%B))
                if u not in (1,r,r*r) or (h,u) in units:
                    exc+=1
                units.add((h,u))
            assert exc<=2
    print('placement',r,m,total,'worst multiplicity' if worst else 'residue tests',worst or 'ok')


def targeted(r,m,count):
    M=2*r**3
    def number(p):
        n=0
        for _ in range(m):
            d=rng.choice([0,M-1,rng.randrange(M),p-1,p,p+1,p+2])
            n=M*n+d
        return n
    for _ in range(count):
        yield number(r+1),number(r*r+1)


def test_intervals():
    r=2
    M=16
    B=12
    D=2
    n=4
    j=18
    h=j+2
    m=22
    assert M**j >= n*D*B**(j+1)
    p=r+1
    heights = [r*B**j+i*D*B**(j+1) for i in range(n)]
    for i,z in enumerate(heights):
        d=i*D
        x=M**h*p+M**(j+1)*(d if d<r else d+4)+M**j*p
        for t in (0,1,M**j//2,M**j-1):
            w=coefficients(r,m,x+t,0)
            assert w[h]==z
            low=sum(w[:j+1])
            for digits in product(range(r),repeat=m-j-1):
                left=sum(u*v for u,v in zip(w[j+1:],digits))
                for above in heights[i+1:]:
                    assert left>above+50 or left+low<above-50
    print('isolated heights',n,'interval',M**j,'spacing',D*B**(j+1))


def span(basis):
    s=[0]
    for g in basis:
        s+= [v^g for v in s]
    return s


def test_two_plus():
    # Four rectangles with two distinct binary tracked digits, hence a
    # four by four array. Every member and every minimum representative.
    r=2
    n=2*r
    U = span([15<<(4*i) for i in range(n)]+[0x1111<<j for j in range(n-1)])
    seen=set()
    minima=0
    for v in range(1<<16):
        if v in seen:
            continue
        coset=[v^u for u in U]
        seen.update(coset)
        lo=min(a.bit_count() for a in coset)
        minima+=sum(a.bit_count()==lo for a in coset)
        # A minimum representative cannot have more than half of
        # any row or column occupied. A single toggle would improve it.
        for b in coset:
            if b.bit_count()==lo:
                for j in range(n):
                    assert ((b>>(n*j))&15).bit_count()<=2
                    assert (b&(0x1111<<j)).bit_count()<=2
    assert len(seen)==65536
    print('distinct plus',len(seen),'arrays',minima,'minimum representatives')
    r=4
    n=2*r
    # Toggle all masks of rows and columns on a six-by-six retained
    # submatrix. Two excluded rows and two excluded columns.
    checks=0
    for rows,cols in product(range(64),repeat=2):
        k,l=rows.bit_count(),cols.bit_count()
        if k+l>6:
            continue
        if not k+l:
            continue
        change=0
        for a,b in product(range(8),repeat=2):
            if ((rows>>a)^(cols>>b))&1:
                change+=1 if a<6 and b<6 else -1
        assert change>0
        checks+=1
    print('avoidance strict cost tests',checks)


def test_duality(N=5):
    # Direct finite test of the dual lift and pairing on a periodic
    # square grid containing transparent, plus and minus seams. Two
    # label digits each have size two. All operations are binary.
    V=list(product(range(N),repeat=2))
    E=list(product(V,range(2)))
    def move(v,i,sign=1):
        a=list(v)
        a[i]=(a[i]+sign)%N
        return tuple(a)
    ends={(v,i):(v,move(v,i)) for v,i in E}
    faces={(v,i):(v,move(v,1-i,-1)) for v,i in E}
    inc={v:[e for e in E if v in ends[e]] for v in V}
    boundary={f:[e for e in E if f in faces[e]] for f in V}
    corners={v:sorted({f for e in inc[v] for f in faces[e]}) for v in V}
    def edge_basis(e,dual):
        v,i=e
        j=v[1-i]%3
        if j==0:
            return [17<<a for a in range(4)]
        out=[]
        plus=(j==1)^dual
        for a in range(4):
            if (a>>(j-1))&1:
                continue
            b=a+(1<<(j-1))
            positions=[1<<a,1<<b,16<<a,16<<b]
            if plus:
                out.append(sum(positions))
            else:
                out.extend(p^positions[0] for p in positions[1:])
        return out
    def pick(values):
        return values[rng.randrange(len(values))]
    def pair(bits,other):
        return (bits&other).bit_count()%2
    def on(e,f,g):
        return (g>>(4*faces[e].index(f)))&15
    b={e:edge_basis(e,False) for e in E}
    bd={e:edge_basis(e,True) for e in E}
    for e in E:
        assert len(b[e])+len(bd[e])==8
        assert all(not pair(u,d) for u in b[e] for d in bd[e])
    def place(v,e,g):
        return sum(on(e,f,g)<<(4*corners[v].index(f)) for f in faces[e])
    def solve(generators):
        table={}
        kernel=[]
        for i,g in enumerate(generators):
            a,z=g,1<<i
            while a and a.bit_length() in table:
                v,w=table[a.bit_length()]
                a^=v
                z^=w
            if a:
                table[a.bit_length()]=(a,z)
            else:
                kernel.append(z)
        def reduce(a):
            z=0
            for p,(v,w) in sorted(table.items(),reverse=True):
                if (a>>(p-1))&1:
                    a^=v
                    z^=w
            return a,z
        return reduce,kernel
    def gen(e,z):
        return sum(on(e,f,z)<<(4*V.index(f)) for f in faces[e])
    reduce={}
    specs={}
    for v in V:
        specs[v]=[(e,g) for e in inc[v] for g in bd[e]]
        reduce[v],_=solve([place(v,e,g) for e,g in specs[v]])
    edges=[(e,g) for e in E for g in b[e]]
    _,ker=solve([gen(e,z) for e,z in edges])
    def field(z):
        a={e:0 for e in E}
        for i,(e,g) in enumerate(edges):
            if (z>>i)&1:
                a[e]^=g
        return a
    def potential(u):
        A={}
        for f in V:
            A[f,f]=0
            for _ in range(4):
                for e in boundary[f]:
                    v,w=ends[e]
                    if (v,f) in A:
                        A[w,f]=A[v,f]^on(e,f,u[e])
                    elif (w,f) in A:
                        A[v,f]=A[w,f]^on(e,f,u[e])
            for e in boundary[f]:
                v,w=ends[e]
                assert A[v,f]^A[w,f]==on(e,f,u[e])
        return A
    dualedges=[(e,g) for e in E for g in bd[e]]
    _,kerd=solve([gen(e,z) for e,z in dualedges])
    trials=0
    nonzero=0
    for trial in range(128):
        raw={e:rng.randrange(256) for e in E}
        if trial%2:
            # Linear combination of a closed dual field and face checks.
            rfield={f:rng.randrange(16) for f in V}
            raw={e:sum(rfield[f]<<(4*i) for i,f in enumerate(faces[e])) for e in E}
            # Add a nontrivial dual cochain converted by the cup product.
            d0={e:0 for e in E}
            dualword=0
            for generator in kerd:
                if rng.randrange(2):
                    dualword ^= generator
            for i,(e,g) in enumerate(dualedges):
                if (dualword>>i)&1:
                    d0[e]^=g
            for f in V:
                verts=[f,move(f,0),move(move(f,0),1),move(f,1)]
                cycle=[(f,0),(move(f,0),1),(move(f,1),0),(f,1)]
                trace=[]
                for v,e in zip(verts,cycle):
                    a=on(e,f,d0[e])
                    for edge in trace+([e] if v!=ends[e][0] else []):
                        raw[edge]^=a<<(4*faces[edge].index(f))
                    trace.append(e)
        d={e:0 for e in E}
        lift={}
        for v in V:
            t=0
            for e in inc[v]:
                t^=place(v,e,raw[e])
            lift[v],label=reduce[v](t)
            for i,(e,g) in enumerate(specs[v]):
                if (label>>i)&1:
                    d[e]^=g
        for f in V:
            bits=0
            for e in boundary[f]:
                bits^=on(e,f,d[e])
            for v in V:
                if f in corners[v]:
                    bits^=(lift[v]>>(4*corners[v].index(f)))&15
            assert not bits
        if trial%2:
            assert not any(lift.values())
            primalword=0
            for generator in ker:
                if rng.randrange(2):
                    primalword ^= generator
            u=field(primalword)
            A=potential(u)
            true=sum(pair(raw[e],u[e]) for e in E)%2
            calc=sum(pair(A[ends[e][0],f],on(e,f,d[e])) for e in E for f in faces[e])%2
            nonzero+=true
            assert true==calc
            trials+=1
    print('duality',N,'grid',len(edges),'qubits',len(ker),'cocycles in basis',trials,'closed and 64 arbitrary syndromes, nonzero pairings',nonzero)


if __name__ == '__main__':
    test_ordering(2,2,product(range(256),repeat=2))
    test_ordering(3,4,targeted(3,4,5000))
    test_ordering(2**20,24,targeted(2**20,24,10000))
    test_intervals()
    test_two_plus()
    test_duality()
