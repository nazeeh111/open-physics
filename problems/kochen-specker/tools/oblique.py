"""Check the finite list of surviving inner products for the tilted grid.

Enumeration of the possible inner products is separate. This file verifies
all 116 terminal cases on that list, using unbounded integer arithmetic.
"""
from collections import Counter
from itertools import combinations, permutations, product, islice
from math import gcd, isqrt, lcm
from pathlib import Path
import json
import lzma
from rectangular import vectors, norm, grid_cnf
from check_five import verify as rup

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def matrix(G):
    a,b,c,d,e,f=G
    assert a>0 and a*d>b*b and (a*d-b*b)*f+2*b*c*e-a*e*e-c*c*d>0
    assert gcd(*G)==1
    return ((a,b,c),(b,d,e),(c,e,f))


def dot(u,v):
    return sum(x*y for x,y in zip(u,v))


def apply(M,v):
    return tuple(dot(row,v) for row in M)


def host(M):
    X=vectors(4)
    H=[set() for v in X]
    for i,v in enumerate(X):
        a,b,c=apply(M,v)
        for j,(x,y,z) in enumerate(X[:i]):
            if a*x+b*y+c*z==0:
                H[i].add(j)
                H[j].add(i)
    active=set(range(len(X)))
    while True:
        dead={i for i in active if len(H[i])<3 or not any(H[i]&H[j] for j in H[i])}
        if not dead:break
        active-=dead
        for i in active:H[i]-=dead
    ids={i:v for v,i in enumerate(sorted(active))}
    V=[X[i] for i in ids]
    E=sorted((ids[j],ids[i]) for i in ids for j in H[i] if j<i)
    T=sorted((ids[k],ids[j],ids[i]) for i in ids for j in H[i] if j<i
             for k in H[i]&H[j] if k<j)
    return V,E,T


def frames(M,V,T):
    for t in T:
        q=[dot(V[i],apply(M,V[i])) for i in t]
        h=[isqrt(q[0]*x) for x in q]
        if any(r*r!=q[0]*x for r,x in zip(h,q)):continue
        m=lcm(*h)
        B=tuple(tuple(x*(m//r) for x in V[i]) for r,i in zip(h,t))
        assert len({dot(x,apply(M,x)) for x in B})==1
        assert all(dot(x,apply(M,y))==0 for x,y in combinations(B,2))
        yield B


def embeds(M,V,T):
    for B in frames(M,V,T):
        dual=[apply(M,v) for v in B]
        if all(max(map(abs,norm(apply(dual,x))))<=4 for x in V):
            return True
    return False


def exceptions(M,V,T):
    fixed=json.loads(Path('cert/upper.json').read_text())['rays']
    assert len(fixed)==31
    index={v:i for i,v in enumerate(V)}
    found=set()
    for B in frames(M,V,T):
        for a,b,c in permutations(B):
            for j,k in product((-1,1),repeat=2):
                image=[]
                for x,y,z in fixed:
                    ray=norm(tuple(x*r+j*y*s+k*z*t for r,s,t in zip(a,b,c)))
                    if ray not in index:break
                    image.append(index[ray])
                if len(image)==31:
                    assert len(set(image))==31
                    found.add(tuple(sorted(image)))
    return sorted(found)


def actions(M,V):
    index={v:i for i,v in enumerate(V)}
    for p in permutations(range(3)):
        for a,b in product((-1,1),repeat=2):
            s=(1,a,b)
            if any(M[p[i]][p[j]]*s[i]*s[j]!=M[i][j] for i in range(3) for j in range(3)):
                continue
            perm=[index[norm(tuple(x[p[j]]*s[j] for j in range(3)))] for x in V]
            assert sorted(perm)==list(range(len(V)))
            yield perm


def verify(folder=Path("cert/skew4")):
    lines=(folder/'list.txt').read_text().splitlines()
    assert len(lines)==116
    seen=set()
    cases=Counter()
    steps=0
    diagonal=set()
    with lzma.open(folder/'exclusions.xz','rb') as proof:
        for case,line in enumerate(lines):
            *s,kind=line.split()
            j,a,b,c,d,e,f,n,m,t=map(int,s)
            assert j==case and kind in ('H','R','D')
            G=a,b,c,d,e,f
            assert G not in seen
            seen.add(G)
            M=matrix(G)
            V,E,T=host(M)
            assert (len(V),len(E),len(T))==(n,m,t)
            cases[kind]+=1
            if kind=='D':
                assert b==c==e==0 and a<=d<=f
                diagonal.add((a,d,f))
            elif kind=='H':
                assert embeds(M,V,T)
            else:
                idx,marks,length=map(int,proof.readline().split())
                assert idx==case and marks>0 and length>0
                masks=[proof.readline().decode('ascii').rstrip('\n') for _ in range(marks)]
                copies=exceptions(M,V,T)
                maps=list(actions(M,V))
                count,F=grid_cnf(V,E,T,copies,maps,masks)
                checked=rup(count,F,islice(proof,length))
                assert length==checked
                steps+=checked
                print('Case',case,'rays',n,'copies',len(copies),'steps',length,flush=True)
        assert not proof.read(1)
    assert cases==dict(D=11,H=52,R=53) and steps==41603
    assert diagonal=={(1,1,1),(1,1,2),(1,1,4),(1,1,5),(1,2,2),(1,2,3),
                      (1,2,4),(1,4,4),(1,4,8),(4,4,5),(4,9,9)}
    print('Checked',len(lines),'surviving metrics',dict(cases),'RUP steps',steps)


if __name__=='__main__':
    verify()
