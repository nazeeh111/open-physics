"""Tetrahedral invariance, exact tests through 33 rays.

Use the order of the logarithmic gaps. No logarithms or floating-point
quantities are computed. The final ten words require an algebraic test.
"""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

SIGN=((1,1,1),(-1,1,1),(1,-1,1),(1,1,-1))


def colour(graph):
    triangles=[]
    for i,j in combinations(range(len(graph)),2):
        if j in graph[i]:
            for k in graph[i]&graph[j]:
                if j<k:triangles.append((1<<i)|(1<<j)|(1<<k))
    blocked=[sum(1<<j for j in row) for row in graph]

    def visit(chosen,forbidden):
        remaining=[b&~forbidden for b in triangles if not b&chosen]
        if not remaining:return chosen
        row=min(remaining,key=int.bit_count)
        while row:
            pick=row&-row
            row-=pick
            ans=visit(chosen|pick,forbidden|blocked[pick.bit_length()-1])
            if ans is not None:return ans
        return None

    answer=visit(0,0)
    if answer is not None:
        assert all(not (answer>>i&1 and answer&blocked[i]) for i in range(len(graph)))
        assert all((answer&t).bit_count()==1 for t in triangles)
    return answer,len(triangles)


def ordered_examples():
    # Two sorted lists of logarithms, written as adjacent nonnegative gaps.
    # Reversing the last two entries of the second list is allowed.
    seen=set()
    for a,b,c,d in product(range(17),repeat=4):
        if not a+b or not c+d:continue
        u=(0,a,b,a+b,c,d,c+d)
        rank={v:j for j,v in enumerate(sorted(set(u)))}
        key=tuple(rank[t] for t in u)
        if key in seen:continue
        seen.add(key)
        yield (0,a,a+b),(0,c,c+d)
        if d:yield (0,a,a+b),(0,c+d,c)


def largest(v):
    return 1+v.index(max(v)) if v.count(max(v))==1 else 0


def row(a,b,j):
    return largest(tuple(a[i]+b[(i-j)%3] for i in range(3)))


def differences(a):
    return tuple(a[(i+1)%3]-a[(i+2)%3] for i in range(3))


def incidences(x,s):
    return sum(1<<i for i,v in enumerate(x) if v==s)


def templates():
    signatures=set()
    count=0
    for x,y in ordered_examples():
        count+=1
        head=(largest(x),row(x,x,1),largest(y),row(y,y,1),
              row(x,y,0),row(x,y,1),row(x,y,2))
        signatures.add((0,head+(largest(x),largest(y))))
        u,v=differences(x),differences(y)
        for s in set(u+v+(0,)):
            signatures.add((1 if s else 3,head+(incidences(u,s),incidences(v,s))))
        signatures.add((1,head+(0,0)))
    print('Ordered representatives',count,'maximal codes',len(signatures),flush=True)
    words=set()
    for m,t in signatures:
        k=7 if m else 9
        options=[(0,x) if x else (0,) for x in t[:k]]
        for w in product(*options):
            words.add((m,w+t[k:]))
    return sorted(words)


@lru_cache(None)
def matches(a,b,offset,key):
    result=[]
    if key:
        for h in range(3):
            i=(key-1+h)%3
            for s,t in product(range(4),repeat=2):
                z=[u*v for u,v in zip(SIGN[s],SIGN[t])]
                if z.count(z[i])==1:
                    result.append((a+4*h+s,b+(0 if b==24 else 4*((h+offset)%3))+t))
    return result


@lru_cache(None)
def planes(a,mask):
    out=[]
    for h,i,s in product(range(3),range(3),range(4)):
        if mask>>((i-h)%3)&1:
            sign=int(SIGN[s][(i+1)%3]==SIGN[s][(i+2)%3])
            out.append((a+4*h+s,24+2*i+sign))
    return out


def decode(m,w):
    a,b,c,d,i,j,k,s,t=w
    graph=[set() for _ in range({0:28,1:33,3:33}[m])]
    groups=[matches(0,0,0,a),matches(0,0,1,b),matches(12,12,0,c),matches(12,12,1,d),
            matches(0,12,0,i),matches(0,12,1,j),matches(0,12,2,k)]
    if m==0:
        groups.extend((matches(0,24,0,s),matches(12,24,0,t)))
    else:
        groups.extend((planes(0,s),planes(12,t)))
        for z in range(3):
            p=24+2*z
            if m==3:groups.append([(p,p+1)])
            groups.append([(30+z,p),(30+z,p+1),(30+z,30+(z+1)%3)])
    for group in groups:
        for x,y in group:
            assert x!=y
            graph[x].add(y);graph[y].add(x)
    # A pair of directions has only one common perpendicular.
    used=set()
    for row in graph:
        for x,y in combinations(sorted(row),2):
            if (x,y) in used:return None
            used.add((x,y))
    return graph


def two():
    raw,accepted=Counter(),Counter()
    last=[]
    for m,w in templates():
        raw[m]+=1
        g=decode(m,w)
        if g is None:continue
        accepted[m]+=1
        if colour(g)[0] is None:last.append((m,''.join(map(str,w))))
    print('Two full orbits, generated',dict(raw),'square-free',dict(accepted),flush=True)
    print('Uncolourable words',last,flush=True)

    assert raw=={0:2368,1:7392,3:1520} and accepted=={0:723,1:2780,3:863}
    assert last==[(1,s) for s in ['032003103', '032020103', '033000345', '033001205', '033031005', '300301054', '300303350', '300330350', '332300122', '332300344']]
    for _,word in last:final_equations(word)
    print('All ten remaining words contradicted by exact equations.')


def final_equations(word):
    a,b,c,d,i,j,k,s,t=map(int,word)
    if (a,b,c,d)==(3,3,2,3):
        # The second entry of X and the third of Y lie strictly below
        # twice their minima. Their largest entries lie strictly above.
        assert s==t and s in (2,4)
        return
    assert (a,b,c,d) in ((0,3,2,0),(0,3,3,0),(3,0,0,3))
    # The block with a same-position edge has magnitudes r^2, r, 1
    # in the order specified by the two plane contacts, up to scale.
    assert (s if a else t)==(3 if c==2 else 5)
    powers=(2,0,1) if c==2 else (2,1,0)
    links=[(o,h-1) for o,h in enumerate([i,j,k]) if h]
    if s*t:
        assert (t if a else s)==4 and 3 in (a,c)
        assert powers==(2,1,0) and links==([(1,0)] if a else [(2,2)])
        # r > 3/4, and 2r^3-r^2+r-1 is strictly increasing.
        assert 3**4+3**2*4**2<4**4
        assert 2*3**3-3**2*4+3*4**2-4**3>0
        return
    assert len(links)==2
    # Linear equations for the other orbit. Store each nonzero entry
    # by sign and exponent, then compute the three signed minors.
    rows=[]
    for off,h in links:
        q=[None]*3
        for pos in range(3):
            x,y=pos,(pos-off)%3
            known,unknown=(x,y) if a else (y,x)
            q[unknown]=(1 if pos==h else -1,powers[known])
        rows.append(q)
    coords=[]
    for m in range(3):
        v=[0]*5
        for sign,r,u in ((1,m+1,m+2),(-1,m+2,m+1)):
            e,h=rows[0][r%3]
            f,k=rows[1][u%3]
            v[h+k]+=e*f*sign
        v[0]+=v[4]
        v[2]-=v[4]
        first=next(x for x in v[:4] if x)
        coords.append(tuple((1 if first>0 else -1)*q for q in v[:4]))
    # These three expressions are positive at the root. The middle
    # expression is the only one below 1 and cannot occur first.
    forms=[(1,1,-1,0),(1,0,0,-1),(0,0,2,0)]
    assert sorted(coords)==sorted(forms) and coords[0]!=forms[1]


# In the repeated-coordinate cases each entry is a signed power of
# sqrt(2), including negative powers. Store sign and exponent.
def cycle(a):return (a[2],a[0],a[1])


def orbit(shape):
    out=set()
    for h in range(3):
        for signs in SIGN:
            v=tuple((s,z) if z is not None else (0,0) for s,z in zip(signs,shape))
            k=next(s for s,z in v if s)
            out.add(tuple((s*k,z) for s,z in v))
        shape=cycle(shape)
    return out


def orthogonal(v,w):
    # Multiply the dot product by four. Its coefficients on 1 and
    # sqrt(2) are integers, which must vanish separately.
    a=[0,0]
    for (s,e),(t,f) in zip(v,w):
        q,r=divmod(e+f+4,2)
        a[r]+=s*t*(1<<q)
    return a==[0,0]


def repeated():
    seen=[]
    count=0
    for exponent in (-2,1,2):   # 1/2, sqrt(2), 2
        full=orbit((0,0,exponent))
        optional=[orbit(w) for w in [(0,None,None),(0,0,0),(None,0,0),
                                     (None,0,exponent),(None,0,-exponent)]]
        assert [len(full)]+list(map(len,optional))==[12,3,4,6,6,6]
        for mask in range(32):
            V=sorted(full.union(*(o for i,o in enumerate(optional) if mask>>i&1)))
            if len(V)>33:continue
            count+=1
            G=[set() for v in V]
            for i,j in combinations(range(len(V)),2):
                if orthogonal(V[i],V[j]):
                    G[i].add(j);G[j].add(i)
            marks,bases=colour(G)
            if marks is None:
                seen.append((exponent,mask,len(V),sum(map(len,G))//2,bases))
                for i in range(len(G)):
                    H=[row-{i} for row in G];H[i]=set()
                    assert colour(H)[0] is not None
    print('One repeated full orbit, cases',count,'exceptions',seen,flush=True)
    assert count==90 and seen==[(1,29,33,72,16)]


if __name__=='__main__':
    repeated()
    two()
