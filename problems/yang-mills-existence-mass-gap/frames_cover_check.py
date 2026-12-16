"""Integer geometry tests for annuli, dyadic tokens, and periodic charts."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

rng=Random(70981)
A=10**4
C=100*A
penalty=101
checks=Counter()

def d(x,y):
    return max(abs(a-b) for a,b in zip(x,y))

def ancestor(x,j):
    return tuple(a>>j for a in x)

def morton(x,b):
    return tuple(((a>>j)&1) for j in range(b-1,-1,-1) for a in x)

def rings(P,jmax):
    N=[sorted(P)]
    parent=[]
    crowd=[]
    for j in range(jmax+23):
        keep=[]
        link={}
        for x in N[j]:
            y=next((p for p in keep if d(x,p)<(2<<j)),None)
            if y is None:
                y=x
                keep.append(y)
            link[x]=y
        N.append(keep)
        parent.append(link)
        busy={x for x in N[j] if any(x!=y and d(x,y)<=C*(1<<j) for y in N[j])}
        crowd.append(busy)
        assert not (set(N[j])-busy-set(keep))
    followers={p:[p] for p in P}
    for j in range(1,jmax+1):
        for p in P:
            followers[p].append(parent[j-1][followers[p][-1]])
            assert d(p,followers[p][-1]) < (2<<j)
    charges=Counter()
    runs=[]
    for j in range(jmax+1):
        for p in crowd[j]:
            q=next(q for q in N[j] if p!=q and d(p,q)<=C*(1<<j))
            k=j+1
            while p in N[k] and q in N[k]:
                k+=1
            assert k<=j+C.bit_length()+1
            charges[(p if p not in N[k] else q,k)]+=1
            checks['crowded']+=1
        for p in set(N[j])-crowd[j]:
            if j and p not in crowd[j-1]:
                continue
            b=j
            while b<jmax and p not in crowd[b+1]:
                b+=1
            runs.append((p,j,b))
            assert all(p in N[k] and p not in crowd[k] for k in range(j,b+1))
            checks['runs']+=1
    assert len(runs)<=len(P)+sum(map(len,crowd[:jmax+1]))
    return runs,crowd,followers

for jmax in (5,8,14,20):
    H=1<<(jmax+32)
    for trial in range(9):
        points=Counter()
        for i in range(3):
            p=tuple(rng.randrange(H,2*H) for _ in range(4))
            points[p]+=rng.randint(2,6)*penalty
            for j in range(12):
                side=1<<(rng.randrange(jmax+1)+(19 if trial%3 else 0))
                q=tuple(a+rng.randint(-side,side) for a in p)
                points[q]+=rng.randint(1,303)
            for j in range(7):
                # Sparse light mass over one of the long candidate rings.
                q=tuple(a+rng.randrange(-10000,10000)*(1<<rng.randrange(jmax+1)) for a in p)
                points[q]+=1
        t=0
        masses=defaultdict(lambda:[0,0])
        tokens=Counter()
        for p in sorted(points,key=lambda p:morton(p,H.bit_length()+2)):
            a=t//penalty
            t+=points[p]
            b=t//penalty
            if b>a:
                tokens[p]+=b-a
            for j in range(H.bit_length()+2):
                v=masses[j,ancestor(p,j)]
                v[0]+=points[p]
                v[1]+=b-a
        for e,k in masses.values():
            assert abs(e-k*penalty)<penalty
            checks['dyadic_masses']+=1
        P=sorted(tokens)
        assert sum(tokens.values())==t//penalty
        runs,crowd,parents=rings(P,jmax)
        for p,a,b in runs:
            r=1<<a
            L=1<<b
            inner={x for x in P if d(x,p)<=2*r}
            outer={x for x in P if d(x,p)<=20*A*L}
            assert inner==outer
            assert all(parents[x][a]==p for x in outer)
            def hits(x,j,radius):
                return all(-radius-((1<<j)-1)<=((z>>j)<<j)-q<=radius for z,q in zip(x,p))
            I={x for x in points if hits(x,a,2*r)}
            O={x for x in points if hits(x,b,6*A*L)}
            assert I<=O
            assert sum(tokens[x] for x in I)==sum(tokens[x] for x in O)
            assert {x for x in points if 10*r<=d(x,p)<=6*A*L}<=O-I
            cubes=len({ancestor(x,a) for x in I})+len({ancestor(x,b) for x in O})
            assert sum(points[x] for x in O-I)<=cubes*penalty
            checks['token_subtractions']+=1
        for p in P:
            for j in range(jmax+1):
                x=tuple(a+(rng.randrange(-A,A+1)<<j) for a in p)
                z=min(P,key=lambda q:d(q,x))
                rho=d(z,x)
                if rho<A:
                    continue
                k=(rho//A).bit_length()-1
                q=parents[z][k]
                assert rho<=d(q,x)<3*A*(1<<k)
                if q not in crowd[k]:
                    a,b=next((a,b) for w,a,b in runs if w==q and a<=k<=b)
                    assert A*(1<<a)<=d(q,x)<=3*A*(1<<b)
                checks['assigned_vertices']+=1

# A family of overlapping cutoffs on a periodic line inside the 4-torus.
# Squared norms are compared exactly, without square roots.
def profile(x,q):
    return max(0,2*q-abs(x))

for q in (4,8,32,128):
    H=32*q
    raw=[p*q for p in range(-2,34)]
    a=[profile(-p,q) for p in raw]
    b=[profile(H-1-p,q) for p in raw]
    assert not sum(x*y for x,y in zip(a,b))  # bad truncation of lifted charts
    def whole(x,p):
        return sum(profile(x+j*H-p,q) for j in (-1,0,1))
    c=[whole(0,p) for p in raw]
    e=[whole(H-1,p) for p in raw]
    assert sum((x-y)**2 for x,y in zip(c,e))<=8
    assert min(sum(x*x for x in c),sum(y*y for y in e))>=4*q*q
    checks['seam_countertests']+=1
print(dict(checks))
