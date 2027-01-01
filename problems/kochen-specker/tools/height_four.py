"""Independent finite height-four exclusion. Python standard library only."""
from collections import Counter
from itertools import combinations, product, permutations
from pathlib import Path
from math import gcd
import lzma,json
from check_five import cnf,verify

if not __debug__:
    raise SystemExit('Assertions must be enabled.')


def primitive(v):
    g=gcd(*v)
    assert g
    h=next(a for a in v if a)
    den=g if h>0 else -g
    return tuple(a//den for a in v)


def graph():
    vectors=sorted({primitive(t) for t in product(range(-4,5),repeat=3) if any(t)})
    assert len(vectors)==289
    near={v:set()for v in vectors}
    for u,v in combinations(vectors,2):
        if sum(a*b for a,b in zip(u,v))==0:
            near[u].add(v)
            near[v].add(u)
    while True:
        dead={v for v,L in near.items() if len(L)<3 or not any(L&near[x] for x in L)}
        if not dead:
            break
        near={v:L-dead for v,L in near.items() if v not in dead}
    V=sorted(near)
    E=[];T=[]
    for k,w in enumerate(V):
        for j,v in enumerate(V[:k]):
            if w not in near[v]:
                continue
            E.append((j+1,k+1))
            for i,u in enumerate(V[:j]):
                if u in near[v] and u in near[w]:
                    T.append((i+1,j+1,k+1))
    assert (len(V),len(E),len(T))==(205,762,110)
    return V,E,T


def rotations(V):
    I={v:i+1 for i,v in enumerate(V)}
    for p in permutations(range(3)):
        for s,t in product((1,-1),repeat=2):
            P=[I[primitive((v[p[0]],s*v[p[1]],t*v[p[2]]))] for v in V]
            assert sorted(P)==list(range(1,len(V)+1))
            yield P


def misses(V,E,T,cert):
    rows=Path(cert).read_text().splitlines()
    seen=set()
    maps=list(rotations(V))
    assert len(rows)==len(set(rows))==144 and len(maps)==24
    for raw in rows:
        assert len(raw)==52 and all(c in '0123456789abcdef' for c in raw)
        m=int(raw,16)
        assert 0<m<1<<len(V)
        labels=[j for j in range(len(V)) if (m>>j)&1]
        for perm in maps:
            marked={perm[j] for j in labels}
            assert all(u not in marked or v not in marked for u,v in E)
            omitted=tuple(i for i,t in enumerate(T,len(V)+1) if marked.isdisjoint(t))
            assert omitted
            seen.add(omitted)
    assert len(seen)==3411 and sum(len(z)==7 for z in seen)==2016
    return sorted(seen,key=lambda z:(len(z),z))


def formula(V,E,T,forbidden,part):
    n=len(V)
    k,F=cnf(n,E,T,[],31)
    for z in forbidden:
        F.append(list(z))
    orbit={i+1 for i,v in enumerate(V)if sorted(map(abs,v))==[1,2,3]}
    R=V.index((1,2,3))+1
    assert {p[R-1]for p in rotations(V)}==orbit and len(orbit)==24
    if part=='pin':
        F.append([R])
    for i,t in enumerate(T,n+1):
        F.append([i]+[-v for v in t])
    incidence=Counter(x for t in T for x in t)
    for t in T:
        for v in t:
            if incidence[v]!=1:
                continue
            out=[]
            for edge in E:
                if v in edge:
                    w=sum(edge)-v
                    if w not in t:
                        out.append(w)
            F.append([-v]+out)
    if part=='none':
        F.extend([[-v]for v in sorted(orbit)])
    else:
        assert part=='pin'
    # The only excluded 31-element choices are checked configurations.
    base=json.loads(Path("cert/upper.json").read_text())["rays"]
    seed=[V.index(tuple(r))+1 for r in base]
    assert len(seed)==len(set(seed))==31
    targets=sorted({tuple(sorted(p[i-1] for i in seed)) for p in rotations(V)})
    assert len(targets)==6
    for target in targets:
        F.append([-v for v in target])
    return k,F


def check(folder):
    folder=Path(folder)
    V,E,T=graph()
    holes=misses(V,E,T,folder/'cover.hex')
    print("Primitive directions 289, eligible",len(V),"edges",len(E),"bases",len(T))
    print("Distinct lists of missed bases",len(holes),"from 144 independent sets and signed permutations")
    for part in ('pin','none'):
        k,F=formula(V,E,T,holes,part)
        print(part,k,"variables",len(F),"clauses",flush=True)
        with lzma.open(folder/('uniq-'+part+'.rup.xz'),'rb')as f:
            print(part,"RUP steps",verify(k,F,f),flush=True)
    print("Only the six signed coordinate images can be uncolourable through 31 rays.")


if __name__=='__main__':
    check('cert/height4')
