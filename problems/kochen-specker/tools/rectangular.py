"""Enumerate viable diagonal metrics and their primitive height-four cores."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations,product
from math import gcd,lcm,isqrt
from pathlib import Path
import json

if not __debug__:raise SystemExit("Keep assertions enabled.")


def norm(x):
    d=gcd(*x)
    if next(v for v in x if v)<0:d=-d
    return tuple(v//d for v in x)


def vectors(h):
    return [(a,b,c) for a in range(h+1) for b in range(-h,h+1)
            for c in range(-h,h+1) if gcd(a,b,c)==1
            and (a>0 or b>0 or (b==0 and c>0))]


def metrics(h):
    # One full row can be made positive and nondecreasing.
    pairs=[t for t in vectors(h)if t.count(0)<=1]
    out=set()
    for (a,b,c),(d,e,f) in combinations(pairs,2):
        x,y,z=b*f-c*e,c*d-a*f,a*e-b*d
        if x*y<=0 or y*z<=0:continue
        for i,j,k in combinations_with_replacement(range(1,h+1),3):
            if gcd(i,j,k)>1:continue
            p,q,r=x*j*k,y*i*k,z*i*j
            if a*d*p+b*e*q+c*f*r==0:
                out.add(tuple(sorted(norm((p,q,r)))))
    return sorted(out)


def graph(D,h=4):
    X=vectors(h)
    n=len(X)
    H=[set() for u in X]
    d,e,f=D
    for i,(x,y,z) in enumerate(X):
        a,b,c=x*d,y*e,z*f
        for j,(u,v,w)in enumerate(X[:i]):
            if a*u+b*v+c*w==0:
                H[i].add(j);H[j].add(i)
    keep=set(range(n))
    while True:
        dead={i for i in keep if len(H[i])<3 or not any(H[i]&H[j] for j in H[i])}
        if not dead:break
        keep.difference_update(dead)
        for i in keep:H[i]-=dead
    I={v:i for i,v in enumerate(sorted(keep))}
    V=[X[i] for i in I]
    E=sorted((I[j],I[i])for i in I for j in H[i]if j<i)
    T=sorted((I[k],I[j],I[i])for i in I for j in H[i]if j<i for k in H[i]&H[j]if k<j)
    return V,E,T


def norm2(D,x):
    return sum(d*a*a for d,a in zip(D,x))


def frames(D,V,T):
    # A triple of orthogonal integer directions with rational ratios of lengths.
    for b in T:
        q=[norm2(D,V[i])for i in b]
        t=[isqrt(q[0]*v) for v in q]
        if any(p*p!=q[0]*v for p,v in zip(t,q)):continue
        L=lcm(*t)
        yield tuple(tuple(x*(L//r) for x in V[i])for i,r in zip(b,t))


def images(D,V,T):
    C=json.loads(Path('cert/upper.json').read_text())['rays']
    I={v:i for i,v in enumerate(V)}
    out=set()
    for B in frames(D,V,T):
        for a,b,c in permutations(B):
            for u,v in product((1,-1),repeat=2):
                S=[]
                for x,y,z in C:
                    ray=norm(tuple(x*r+u*y*s+v*z*t for r,s,t in zip(a,b,c)))
                    if ray not in I:break
                    S.append(I[ray])
                if len(S)==31:
                    assert len(set(S))==31
                    out.add(tuple(sorted(S)))
    return sorted(out)


def embedding(D,V,T):
    for B in frames(D,V,T):
        image=[norm(tuple(sum(d*x*y for d,x,y in zip(D,a,v))for a in B))for v in V]
        if all(max(map(abs,row))<=4 for row in image):
            return B
    return None


def tag(d):
    return '-'.join(map(str,d))


def readmark(word,n,E):
    assert isinstance(word,str) and 0<len(word)<=(n+3)//4
    m=int(word,16)
    assert 0<=m<1<<n and format(m,'x')==word
    marked={j for j in range(n) if m>>j&1}
    assert all(i not in marked or j not in marked for i,j in E)
    return marked


def treecheck(d,V,E,T,data):
    def bits(row):
        return sum(1<<i for i in row)
    copies=list(map(bits,images(d,V,T)))
    rows=[]
    for word in data['masks']:
        selected=readmark(word,len(V),E)
        rows.append([bits(t) for t in T if selected.isdisjoint(t)])
    steps=iter(data['tree'])
    def node(have):
        j=next(steps)
        assert type(j) is int
        if j==-1:
            assert have in copies
            return
        assert 0<=j<len(rows)
        for t in rows[j]:
            add=have|t
            assert add!=have
            if add.bit_count()<=31:
                node(add)
    node(0)
    assert next(steps,'end')=='end'
    return len(data['tree'])


def grid_cnf(V,E,T,copies,maps,words):
    # Variable numbers start at 1. A triple variable is equivalent to having
    # chosen all its rays. There are no variables for the edges.
    n=len(V)
    count=n+len(T)
    edges=[[]for v in V]
    bases=[[]for v in V]
    F=[]
    for j,t in enumerate(T,n+1):
        F.append([-i-1 for i in t]+[j])
        for i in t:
            F.append([-j,i+1])
            bases[i].append(j)
    for a,b in E:
        edges[a].append(b)
        edges[b].append(a)
    for i,L in enumerate(edges):
        F.append(bases[i]+[-i-1])
        for x in L:
            for y in L:
                if x<y:F.append([-i-1]+[j+1 for j in L if j!=x and j!=y])
    names={}
    for i in range(1,n+1):
        for j in range(1,min(i,31)+1):
            count+=1
            names[i,j]=count
            F.append([-i,count]if j==1 else [-i,-names[i-1,j-1],count])
            if i>j:F.append([-names[i-1,j],count])
        if i>31:F.append([-names[i-1,31],-i])
    for row in copies:F.append([-v-1 for v in row])
    missing={}
    for word in words:
        S=readmark(word,n,E)
        for perm in maps:
            marked={perm[i]for i in S}
            assert all(i not in marked or j not in marked for i,j in E)
            row=tuple(k for k,t in enumerate(T,n+1)if marked.isdisjoint(t))
            missing[row]=None
    assert missing and () not in missing
    F.extend(map(list,missing))
    return count,F


def formula(d,V,E,T,folder):
    n=len(V)
    copies=images(d,V,T)
    assert len(copies)==6
    index={p:i for i,p in enumerate(V)}
    maps=[]
    for p in permutations(range(3)):
        if tuple(d[i] for i in p)!=d:continue
        for a,b in product((-1,1),repeat=2):
            m=[index[norm((v[p[0]],a*v[p[1]],b*v[p[2]]))]for v in V]
            assert sorted(m)==list(range(n))
            maps.append(m)
    assert len(maps)==8
    words=(folder/(tag(d)+'-eq.hex')).read_text().splitlines()
    count,F=grid_cnf(V,E,T,copies,maps,words)
    print("Metric",d,n,"rays",len(words),"masks",count,"variables",len(F),"clauses",flush=True)
    return count,F


def short_certificates(folder):
    marks={}
    trees={}
    with (folder/'short.txt').open() as f:
        for _ in range(37):
            name,word=next(f).split()
            marks[name]=word
        for _ in range(5):
            name,n,k=next(f).split()
            masks=[next(f).strip() for _ in range(int(n))]
            tree=list(map(int,next(f).split()))
            assert len(tree)==int(k)
            trees[name]={'masks':masks,'tree':tree}
        assert not f.read()
    assert len(marks)==37 and len(trees)==5
    return marks,trees


def verify(folder=Path('cert/rect4')):
    import lzma
    from check_five import verify as rup
    m,tr=short_certificates(folder)
    processed=Counter()
    D=metrics(4)
    assert len(D)==533
    for d in D:
        V,E,T=graph(d)
        if not V:
            processed['empty']+=1
        elif tag(d) in m:
            green=readmark(m.pop(tag(d)),len(V),E)
            assert all(not green.isdisjoint(t)for t in T)
            processed['colouring']+=1
        elif tag(d) in tr:
            length=treecheck(d,V,E,T,tr.pop(tag(d)))
            print("Tree",d,len(V),"rays",length,"nodes",flush=True)
            processed['tree']+=1
        elif d in ((1,1,2),(1,2,2)):
            k,F=formula(d,V,E,T,folder)
            with lzma.open(folder/(tag(d)+'-eq.rup.xz'),'rb')as fp:
                print('Metric',d,'verified RUP steps',rup(k,F,fp),flush=True)
            processed['RUP']+=1
        else:
            basis=embedding(d,V,T)
            assert basis is not None
            length={norm2(d,u)for u in basis}
            assert len(length)==1 and min(length)>0
            assert all(sum(i*j*a for i,j,a in zip(u,v,d))==0 for u,v in combinations(basis,2))
            print('Isometric embedding',d,len(V),'rays',basis,flush=True)
            processed['height four']+=1
    assert not m and not tr and processed=={'empty':485,'colouring':37,'tree':5,'RUP':2,'height four':4}
    print("All",sum(processed.values()),"metrics accounted for",dict(processed))


if __name__=='__main__':verify()
