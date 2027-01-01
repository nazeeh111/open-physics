"""Independent polynomial proof kernel, with exponent tuples and rational coefficients."""
from fractions import Fraction
from itertools import combinations
def verify_chart(G,description):
    seed,plan,cert=description
    x,y=seed
    assert x!=y and y in G[x]
    nv=sum(m for m,*_ in plan)
    origin=(0,)*nv
    one={origin:1}
    def read(q):
        a={}
        for k,v in q:
            assert type(k)==type(v)==int and 0<=k<256**nv and v
            key=tuple(k.to_bytes(nv,'little'))
            assert key not in a
            a[key]=v
        return a
    def alloc(index):
        return {tuple(int(j==index) for j in range(nv)):1}
    def plus(a,b,f=1):
        t=dict(a)
        for k,v in b.items():
            t[k]=t.get(k,0)+f*v
            if not t[k]:del t[k]
        return t
    def prod(a,b):
        out={}
        for i,c in a.items():
            for j,d in b.items():
                z=tuple(u+v for u,v in zip(i,j))
                out[z]=out.get(z,0)+c*d
        return {z:v for z,v in out.items() if v}
    def divides(divisor,f):
        assert divisor
        z=max(divisor)
        while f:
            m=max(f)
            q=tuple(a-b for a,b in zip(m,z))
            if any(a<0 for a in q):return False
            ratio=Fraction(f[m],divisor[z])
            f=plus(f,prod({q:-ratio},divisor))
        return True
    def prop(a,b):
        assert a and b
        j=max(a)
        assert j in b
        return not plus(a,b,-Fraction(a[j],b[j]))
    def dot(a,b):
        out={}
        for p,q in zip(a,b):out=plus(out,prod(p,q))
        return out
    def cross(v,w):
        a,b,c=v;d,e,f=w
        return [plus(prod(b,f),prod(c,e),-1),plus(prod(c,d),prod(a,f),-1),plus(prod(a,e),prod(b,d),-1)]
    V={x:[one,{},{}],y:[{},one,{}]}
    used=0
    for m,v,i,j in plan:
        assert m in (0,1) and v not in V and i!=j and v in G[i]
        w=cross(V[i],V[j])
        if m==1:
            # j lies on i's equator, so w and V[j] span the equator.
            # v != j justifies setting the coefficient of w to one.
            assert j in G[i]
            q=alloc(used);used+=1
            w=[plus(z,prod(q,l)) for z,l in zip(w,V[j])]
        else:assert v in G[j]
        V[v]=w
    assert set(V)==set(range(len(G)))
    def asserted(k):
        t,*v=k
        if t=='I':assert not v;return [one]
        if t=='V':assert len(v)==1;return V[v[0]]
        i,j=v
        assert i!=j
        if t=='D':return cross(V[i],V[j])
        assert t=='N' and any(a!=j and b!=i and b in G[a] for a in G[i] for b in G[j])
        return [dot(V[i],V[j])]
    def sturm(f):
        variables={j for k in f for j,e in enumerate(k) if e}
        assert len(variables)==1
        j=variables.pop()
        def degree(g):return max(g)
        p={k[j]:Fraction(c) for k,c in f.items()}
        q={k-1:k*c for k,c in p.items() if k}
        seq=[p,q]
        while q:
            residue=p.copy()
            while residue and degree(residue)>=degree(q):
                i,t=degree(residue),degree(q)
                coeff=residue[i]/q[t]
                residue=plus(residue,{u+i-t:v for u,v in q.items()},-coeff)
            p,q=q,{u:-v for u,v in residue.items()}
            if q:seq.append(q)
        def changes(sign):
            L=[(g[degree(g)]*sign**degree(g))>0 for g in seq]
            return sum(x!=y for x,y in zip(L,L[1:]))
        assert changes(-1)==changes(1)
    def bernstein(f,trees):
        # On a leaf, substitute x=(l+h*t)/(m-l+(m-h)*t) in the original
        # polynomial and clear the positive denominators. No recurrence from
        # the proof generator is reused.
        from itertools import product
        if f.get(origin,0)<0:f={k:-v for k,v in f.items()}
        assert f.get(origin,0)>0
        units=[2 if all(k[j]%2==0 for k in f) else 1 for j in range(nv)]
        degrees=[max(k[j] for k in f)//units[j] for j in range(nv)]
        signs=list(product(*[([1,-1] if v==1 else [1]) for v in units]))
        assert len(signs)==len(trees)
        def visit(box,tree,sign):
            if tree:
                i,l,r=tree
                a,b,m=box[i]
                assert 0<=i<nv
                visit(box[:i]+[(2*a,a+b,2*m)]+box[i+1:],l,sign)
                visit(box[:i]+[(a+b,2*b,2*m)]+box[i+1:],r,sign)
                return
            total={}
            for key,c in f.items():
                term={origin:c}
                for j,e in enumerate(key):
                    a,b,m=box[j]
                    if sign[j]==-1 and e%2:term={v:-t for v,t in term.items()}
                    for k in range(degrees[j]):
                        u,v=(a,b) if k<e//units[j] else (m-a,m-b)
                        factor=plus({origin:u} if u else {},alloc(j),v)
                        term=prod(term,factor)
                total=plus(total,term)
            assert total.get(origin,0)>0 and min(total.values())>=0
        for tree,sign in zip(trees,signs):visit([(0,1,1)]*nv,tree,sign)
    def nz(f,proof,positive=False):
        assert f
        kind,*data=proof
        if kind=='bern':
            assert not positive
            bernstein(f,data[0])
        elif kind=='sturm':
            assert not positive
            sturm(f)
        elif kind=='div':
            assert not positive and all(divides(f,a) for a in asserted(data))
        elif kind=='prod':
            assert not positive and len(f)==1
            support=[j for j,e in enumerate(next(iter(f))) if e]
            assert len(support)==len(data[0])
            for j,t in zip(support,data[0]):nz(alloc(j),t)
        elif kind in ('all','sos'):
            total={};p=[]
            for a,b,v in data[0]:
                assert a>0 and b>0
                h=read(v);p.append(h)
                total=plus(total,prod(h,h),Fraction(a,b))
            assert prop(f,total)
            if positive:assert f[max(f)]>0
            if kind=='sos':nz(p[data[1]],data[2])
            else:
                # If the sum vanished, each monomial square would vanish.
                mon=[next(iter(q)) for q in p if len(q)==1]
                for a in asserted(data[1]):
                    assert all(any(all(i==0 or j for i,j in zip(m,u)) for m in mon) for u in a)
        elif kind=='disc':
            assert not positive
            j,t=data
            coeff=[{}, {}, {}]
            for m,c in f.items():
                assert m[j]<=2
                coeff[m[j]][m[:j]+(0,)+m[j+1:]]=c
            a,b,c=coeff
            # 4ac-b^2 = 4a f - (2a x+b)^2 is strictly positive.
            nz(plus(plus({},prod(a,c),4),prod(b,b),-1),t,True)
        else:raise AssertionError(kind)
    if cert[0]=='same':
        _,i,j=cert
        assert i!=j and not any(cross(V[i],V[j]))
    elif cert[0]=='edge':
        _,i,j,fs,proofs=cert
        assert j in G[i] and len(fs)==len(proofs)
        f=one
        for encoded,w in zip(fs,proofs):
            p=read(encoded);nz(p,w);f=prod(f,p)
        assert prop(dot(V[i],V[j]),f)
    elif cert[0]=='eliminate2':
        # If both factors vanish, the five row polynomials all vanish at
        # X=a^2. Their coefficient matrix must have zero determinant.
        from itertools import permutations
        _,steps,pf=cert
        assert nv==2 and len(steps)==2
        nz(alloc(1),pf)
        rows=[]
        for (i,j,fs,proofs),d in zip(steps,[2,3]):
            assert j in G[i] and len(fs)==len(proofs) and proofs.count(None)==1
            full=one
            for terms,q in zip(fs,proofs):
                part=read(terms)
                full=prod(full,part)
                if q is None:rem=part
                else:nz(part,q)
            assert prop(dot(V[i],V[j]),full)
            co=[{} for _ in range(d+1)]
            for (e,t),c in rem.items():
                assert e%2==0 and e//2<=d
                co[e//2][(0,t)]=c
            for k in range(5-d):
                rows.append([{}]*k+co+[{}]*(4-d-k))
        det={}
        for sigma in permutations(range(5)):
            v=one
            for i,j in enumerate(sigma):v=prod(v,rows[i][j])
            inv=sum(a>b for a,b in combinations(sigma,2))
            det=plus(det,v,(-1)**inv)
        # A nonzero multiple of Y^5 (Y+1)^3 (Y^3+(Y-1)^2), Y=b^2>0.
        goal={(0,10):1}
        for _ in range(3):goal=prod(goal,{(0,2):1,origin:1})
        assert prop(det,prod(goal,{(0,6):1,(0,4):1,(0,2):-2,origin:1}))
    elif cert[0] in ('ideal','ideallex'):
        _,steps,end=cert
        basis=[]
        def key(m):return (sum(m),tuple(reversed(m))) if cert[0]=='ideal' else tuple(reversed(m))
        def lead(p):return max(p,key=key)
        def reduce_by_basis(f):
            # Ordinary rational polynomial reduction. No factor is cancelled here.
            result={}
            while f:
                u=lead(f)
                for g in basis:
                    v=lead(g)
                    diff=tuple(i-j for i,j in zip(u,v))
                    if min(diff,default=0)<0:continue
                    term={diff:Fraction(f[u],g[v])}
                    f=plus(f,prod(term,g),-1)
                    break
                else:
                    result[u]=f[u]
                    f={k:r for k,r in f.items() if k!=u}
            return result
        def shifted(f,m):
            t=lead(f)
            shift=tuple(i-j for i,j in zip(m,t))
            return prod({shift:Fraction(1,f[t])},f)
        stopped=False
        for relation,fs,proofs in steps:
            assert not stopped and len(fs)==len(proofs)
            kind,i,j=relation
            if kind=='e':
                assert j in G[i]
                f=dot(V[i],V[j])
            else:
                assert kind=='s'
                a,b=basis[i],basis[j]
                t=tuple(max(i,j) for i,j in zip(lead(a),lead(b)))
                f=plus(shifted(a,t),shifted(b,t),-1)
            goal=reduce_by_basis(f)
            full=one;new=one;used=set()
            for terms,pf in zip(fs,proofs):
                p=read(terms)
                full=prod(full,p)
                if pf is not None:nz(p,pf)
                elif tuple(sorted(p.items())) not in used:
                    used.add(tuple(sorted(p.items())))
                    new=prod(new,p)
            assert prop(full,goal)
            if not used:stopped=True
            else:basis.append(new)
        if end[0]=='stop':assert stopped
        else:
            assert end[0]=='vanish'
            for a in asserted(end[1]):assert not reduce_by_basis(a)
    else:raise AssertionError(cert[0])
