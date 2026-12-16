"""Rational controls for the conditional frame and skeleton comparisons."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict,Counter

counts=Counter()
def variation(rows,i):
    # Nodes to retain are i. Conditional variance means E Var(f|x_i).
    bins=defaultdict(lambda:[0,0,0])
    for x,p,t in rows:
        k=tuple(x[a] for a in i)
        b=bins[k]; b[0]+=p; b[1]+=p*t; b[2]+=p*t*t
    return sum(c-Q(b*b,a) for a,b,c in bins.values())/sum(b[0] for b in bins.values())

def proj(rows,i):
    bins=defaultdict(lambda:[0,0])
    for x,p,t in rows:
        k=tuple(x[a] for a in i)
        b=bins[k]; b[0]+=p; b[1]+=p*t
    return [(k,a,Q(b,a)) for k,(a,b) in bins.items()]

# Uniform and correlated columns of independent two-spin increments.
for T in (1,2,3):
    for t in (1,2,5):
        rows=[]
        for x in product((0,1),repeat=2*(T+1)):
            g=tuple(x[q]^x[q+2] for q in range(2*T))
            v=t**sum(g[2*i]==g[2*i+1] for i in range(T))
            f=3*(x[0]^x[-1]) + sum((-1)**j*(x[j]^x[(j+3)%len(x)]) for j in range(len(x)))
            rows.append((x,v,f))
            u=x[:2]+g
            r=list(u[:2])
            for j in range(2*T):
                r.append(r[j]^u[j+2])
            assert tuple(r)==x
            counts['frames']+=1
        V=variation(rows,())
        columns=sum(variation(rows,range(a,len(rows[0][0]),2)) for a in (0,1))
        # Independent-array single-vertex heat-bath gap = 2/(t+1).
        assert columns>=Q(2,t+1)*V
        transformed=[(x[:2]+tuple(x[j]^x[j+2] for j in range(2*T)),p,t0) for x,p,t0 in rows]
        assert sum(variation(transformed,range(a,len(rows[0][0]),2)) for a in (0,1))==columns
        projvar=sum(variation(proj(transformed,[2*i,2*i+1]),[]) for i in range(1,T+1))
        assert projvar<=V
        counts['column_gaps']+=1

# Cyclic full law with skeleton and nonlocal observable.
for N in (3,4,5):
    Z=2*N
    rows=[]
    for x in product((0,1),repeat=Z):
        w=1
        for j in range(Z):
            if x[j]==x[(j+1)%Z]:
                w*=1+(j%3)
        f=4*(x[0]^x[2]^x[5]) + x[-1] + sum((j+1)*x[j] for j in range(Z))
        rows.append((x,w,f))
    support=list(range(0,Z,2))
    P=proj(rows,support)
    inner=variation(rows,support)
    assert variation(rows,[])==variation(P,[])+inner
    assert inner<=sum(variation(rows,[i for i in range(Z) if i!=j]) for j in range(1,Z,2))
    for j in range(N):
        gap=[(2*j-1)%Z,2*j,2*j+1]
        base=variation(P,[i for i in range(N) if i!=j])
        large=variation(rows,[i for i in range(Z) if i not in gap])
        tiny=variation(rows,[i for i in range(Z) if i!=2*j])
        assert base<=large
        if base>tiny:
            counts['missing_incident_gaps']+=1
        counts['skeleton_nodes']+=1
assert counts['missing_incident_gaps']
print(dict(counts))
