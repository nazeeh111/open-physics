"""Check the conflict lists and their joint size bound in MIRRORS.md.

Run from the problem directory. This checker builds its own lists using
orthogonal projections, one per symmetry orbit, and compares exactly to
the independent cross product traversal in src/faces.cpp.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
import json
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def canonical(v):
    d = gcd(*v)
    assert d
    if next(x for x in v if x)<0:
        d = -d
    return tuple(x//d for x in v)


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]


def mate(x,p):
    a,b,c=p
    u,v,w=x
    return canonical((b*w-c*v,c*u-a*w,a*v-b*u))


def bases(U):
    return {frozenset((x,y,z)) for x,y in combinations(sorted(U),2) if not dot(x,y)
            for z in [mate(x,y)] if z in U}


axes = tuple(tuple(int(i==j) for j in range(3)) for i in range(3))
corners = tuple((1,b,c) for b in (1,-1) for c in (1,-1))
poles = {canonical(v) for v in product((-1,0,1),repeat=3) if 0 in v and any(v)}
ordinary = {canonical(v) for v in product(range(-2,3),repeat=3) if any(v)}
assert len(ordinary)==49 and len(poles)==9


def scaled(a,t,m):
    return canonical(tuple(v*m if i==t else v for i,v in enumerate(a)))


def tilted(a,t):
    return canonical(tuple(v if i==t else -2*v for i,v in enumerate(a)))


def maps(faces):
    for s in corners:
        for p in permutations(range(3)):
            def change(v,s=s,p=p):
                return canonical(tuple(a*v[b] for a,b in zip(s,p)))
            if set(map(change,faces))==set(faces):
                yield p,change


def mandatory(c):
    R = {tilted(a,t) for a in corners[:c] for t in range(3)}
    for a in corners[c:]:
        R.update(axes)
        R.update(scaled(a,t,0) for t in range(3))
    assert len(R)==(9,12,14,15,12)[c]
    return frozenset(R)


def arrangement(c,i,a):
    # Build the maximal core explicitly. Every used anchor brings
    # its necessary companions, even if they lie in the fixed set.
    selected = {axes[i],a}
    selected.update(scaled(a,j,0) for j in range(3) if i!=j)
    active = poles-selected
    assert len(active)==6
    core = poles.union(corners)
    pre = {}
    for b in corners:
        for t in range(3):
            r = scaled(b,t,-2)
            p, = (v for v in poles if not dot(r,v))
            assert not dot(b,p) and not dot(b,r)
            core.add(r)
            if b!=a and p in active:
                pre[r] = {r,b,p}
            if b in corners[:c]:
                u,w = tilted(b,t), scaled(b,t,4)
                core.update((u,w))
                assert not dot(w,u) and not dot(u,p) and not dot(w,p)
                if t==i:
                    pre[u] = {u}
                elif p in active:
                    pre[w] = {p,u,w}
    selected.update(pre)
    assert selected<=core
    assert all(dot(x,y) for x,y in combinations(selected,2))
    assert all(len(B&selected)==1 for B in bases(core))
    assert selected-set(pre)-poles=={a}
    return core, active, pre


def conflicts(fixed,core,active,pre):
    # Work with the union itself, paying for poles as soon as they occur.
    @lru_cache(maxsize=100000)
    def follow(x):
        out=[]
        for p in active:
            m,n=dot(x,p),dot(p,p)
            if m==0 or m*m==n*dot(x,x):
                continue
            y=canonical(tuple(n*u-m*v for u,v in zip(x,p)))
            if y in core:
                continue
            z=mate(y,p)
            if z not in core:
                out.append((y,z,p))
        return out

    records=set()
    def walk(required,chosen):
        if len(required)>28:
            return
        for y,z,p in follow(chosen[-1]):
            if y in required or z in required:
                continue
            new=required.union((y,z,p))
            if len(new)>30:
                continue
            if any(not dot(y,q) for q in chosen):
                records.add(new-fixed)
                continue
            for x in pre:
                if not dot(y,x) and len(new|pre[x])<=30:
                    records.add((new|pre[x])-fixed)
            walk(new,chosen+(y,))
    for x,S in pre.items():
        walk(fixed|S,(x,))
    follow.cache_clear()
    return records


def read(stream,c):
    def row():
        n,*q=map(int,next(stream).split())
        assert 3*n==len(q)
        S=frozenset(zip(*[iter(q)]*3))
        assert len(S)==n and all(v==canonical(v) for v in S)
        return S
    fixed=row()
    assert fixed==mandatory(c)
    data={}
    for i,a in product(range(3),corners):
        r=next(stream).split()
        assert r[0]=='G' and tuple(map(int,r[1:5]))==(i,*a)
        n=int(r[5])
        batch={row() for _ in range(n)}
        assert len(batch)==n and all(not s&fixed and len(s)+len(fixed)<=30 for s in batch)
        data[i,a]=batch
    assert not list(stream)
    return data


def compare(c,table):
    fixed=mandatory(c)
    seen=set()
    n=0
    active={}
    for i,a in table:
        core,A,pre=arrangement(c,i,a)
        active[i,a]=A
        if (i,a) in seen:
            continue
        n+=1
        rows=conflicts(fixed,core,A,pre)
        for perm,change in maps(corners[:c]):
            key=perm.index(i),change(a)
            assert key in table
            assert {frozenset(map(change,r)) for r in rows}==table[key]
            seen.add(key)
    assert seen==set(table)
    print('Triples',c,'orbits',n,'lists agree',sum(map(len,table.values())),flush=True)
    return core,tuple(active.values())


def covers(fixed,groups,core,pairs=None):
    """Branch on a still-uncovered orientation. Pay for actual rays."""
    universe=sorted(set().union(*(s for L in groups for s in L)))
    number={x:i for i,x in enumerate(universe)}
    def mask(S):
        return sum(1<<number[v] for v in S)
    expensive=mask(set(number)&core)
    slack=30-len(fixed)-2*(pairs or 0)
    assert fixed<=core and slack>=0 and groups
    leaves=set()
    def visit(have,need,left):
        spare=slack-(have&expensive).bit_count()
        assert spare>=0
        next_rows=[]
        for block in need:
            choices=[]
            for row in block:
                y=row&~have
                if not y:
                    break
                if y.bit_count()<=left and (pairs is None or (y&expensive).bit_count()<=spare):
                    choices.append(y)
            else:
                if not choices:
                    return
                next_rows.append(choices)
        if not next_rows:
            leaves.add(fixed|{x for x in universe if (have>>number[x])&1})
            return
        k=min(range(len(next_rows)),key=lambda j:len(next_rows[j]))
        done=[]
        for y in sorted(next_rows.pop(k),key=lambda r:(r.bit_count(),r)):
            if any(d&y==d for d in done):
                continue
            done.append(y)
            visit(have|y,next_rows,left-y.bit_count())
    visit(0,[sorted(map(mask,L)) for L in groups],30-len(fixed))
    return leaves


def special(c,table,core,active):
    if c>=3:
        return
    masks={p:sum(1<<j for j,L in enumerate(active) if p in L) for p in poles}
    assert len(set(masks.values()))==9 and all(q.bit_count()==8 for q in masks.values())
    def unique_pole(v):
        p,=(p for p in poles if not dot(p,v))
        return p
    fixed=mandatory(c)
    for pairs in (8,9):
        slack=30-len(fixed)-2*pairs
        if slack<0:
            continue
        if pairs==8:
            omit=set()
            for r in range(3,9):
                for order in combinations(poles,r):
                    m=(1<<12)-1
                    for p in order:
                        m&=masks[p]
                    if m:
                        omit.add(m)
            assert len(omit)==95
        else:
            omit=set(masks.values())
        # Record in which orientations all free pairs in a support
        # are active. Every omitted orientation needs this when g=8.
        def allowed(row):
            m=(1<<12)-1
            if pairs==8:
                for v in row-core:
                    m&=masks[unique_pole(v)]
            return m
        valid=[[(S,allowed(S)) for S in L if len(S&core)<=slack] for L in table.values()]
        counts=0
        for m in sorted(omit):
            groups=[[S for S,e in batch if not m&~e]
                    for j,batch in enumerate(valid) if not (m>>j)&1]
            if all(groups):
                counts+=1
                assert not covers(fixed,groups,core,pairs), (c,pairs,m)
        print('Triples',c,'pairs',pairs,'omissions checked',len(omit),'nonempty',counts,flush=True)


def extend(roots):
    """Remaining ordinary leaves need at most three additional rays."""
    # The 61 rays include the mates of every exceptional half-size ray.
    pool=ordinary|{scaled(b,t,4) for b in corners for t in range(3)}
    assert len(pool)==61
    assert all(mate(x,p) in pool for p in poles for x in pool if not dot(x,p))
    extra=set()
    for p in poles:
        for v in pool-{p}:
            x=mate(v,p)
            if x in pool:
                continue
            y=mate(x,p)
            if y in pool:
                continue
            if any(q!=p and not dot(y,q) for q in pool):
                extra.add(frozenset((x,y)))
    U=sorted(pool.union(*(s for s in extra)))
    idx={x:1<<i for i,x in enumerate(U)}
    def code(s):
        return sum(idx[x] for x in s)
    adj={idx[x]:code(y for y in U if not dot(x,y)) for x in U}
    tri=sorted(map(code,bases(U)))
    def test(m):
        B=[b for b in tri if not b&~m]
        def go(open_rays,need,chosen):
            if not need:
                return chosen
            a=min((b&open_rays for b in need),key=int.bit_count)
            while a:
                x=a&-a
                a-=x
                sel=go(open_rays&~adj[x],[b for b in need if not b&x],chosen|x)
                if sel is not None:
                    return sel
            return None
        s=go(m,B,0)
        if s is None:
            return False
        assert not s&~m
        assert all((s&b).bit_count()==1 for b in B)
        assert all(not (x&s and e&s) for x,e in adj.items())
        return True
    CK=code(map(tuple,json.loads(Path('cert/upper.json').read_text())['rays']))
    assert not test(CK) and all(test(CK^x) for x in adj if x&CK)
    cases=set()
    for r in roots:
        assert r<=ordinary and 27<=len(r)<=30
        base=code(r)
        # A smaller extension sits in one of the size-30 extensions.
        for outside in [frozenset(),*extra]:
            k=30-len(r)-len(outside)
            if k>=0:
                for Y in combinations(sorted(pool-r),k):
                    cases.add(base|code(outside)|code(Y))
    print('Residual unions',Counter(map(len,roots)),'new pairs',len(extra),
          'size-30 extensions',len(cases),flush=True)
    for m in sorted(cases):
        assert m.bit_count()==30 and test(m)


def main():
    roots=set()
    for c in range(5):
        if len(sys.argv)>1:
            lines=Path(sys.argv[1].format(c)).read_text().splitlines()
        else:
            lines=subprocess.check_output(['scratch/faces',str(c)],text=True).splitlines()
        table=read(iter(lines),c)
        core,A=compare(c,table)
        if not c:
            CK=set(map(tuple,json.loads(Path('cert/upper.json').read_text())['rays']))
            assert all(any(S<=CK for S in L) for L in table.values())
        fixed=mandatory(c)
        here=covers(fixed,list(table.values()),core)
        print('Triples',c,'residual unions',len(here),Counter(map(len,here)),flush=True)
        roots.update(here)
        special(c,table,core,A)
    extend(roots)
    print('Nine planes verified through 30.')


if __name__=='__main__':
    main()
