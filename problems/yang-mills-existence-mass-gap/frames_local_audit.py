"""Finite exact controls for the local Gaussian frame estimates."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

rng=Random(403096)
counts=Counter()

# Number of roots yielding a rounded point and the one-step perturbation.
for l in range(1,101):
    for j in range(1,l+1):
        points=Counter((z*j)//l for z in range(-l,l+1))
        assert max(points.values()) <= (l+j-1)//j
        for z in range(-l+1,l+1):
            assert 1+((z-1)*j)//l-(z*j)//l in (0,1)
        counts["multiplicities"]+=1

# Dyadic subcube to parent: ordered paths, each unoriented edge at most m^4.
for m in [2,4,8]:
    for bit in product([0,1],repeat=3):
        traffic=Counter()
        lower=tuple(m*b//2 for b in bit)
        for a in product(*(range(x,x+m//2) for x in lower)):
            for b in product(range(m),repeat=3):
                for i in range(3):
                    for q in range(min(a[i],b[i]),max(a[i],b[i])):
                        traffic[(i,b[:i],q,a[i+1:])]+=1
        assert max(traffic.values()) <= m**4
        counts["dyadic_children"]+=1

# Metric-cover split count using arbitrary uneven edge mass assigned to cells.
for n in [2,4,8,16,32,64]:
    for trial in range(18):
        weights=Counter()
        for j in range(260):
            p=tuple(rng.randrange(n) for _ in range(3))
            weights[p]+=1 if trial%3==0 else rng.randrange(1,100)**(1+trial%5)
        mass={(p,1):v for p,v in weights.items()}
        for p,v in weights.items():
            m=2
            while m<=n:
                cell=(tuple((x//m)*m for x in p),m)
                mass[cell]=mass.get(cell,0)+v
                m*=2
        for q in [1,2,3,4,7,11,18,32,50]:
            # sum d^4 = 1/n, t = 1/q.
            split=Counter()
            for (p,m),v in mass.items():
                if m>=2 and m*v*q**4>n*sum(weights.values()):
                    split[m]+=1
            for m,a in split.items():
                assert a<=(n//m)**3 and a*n <= m*q**4
            assert 1+7*sum(split.values()) <= 24*q**3
            counts["adaptive_nets"]+=1

# Packing for the mass-controlled radii on periodic boxes with reduced cap
# floor(H/3). The proof only needs cap comparable to H. A dense all-bad
# example also exercises the fallback R=1 when even the first test fails.
for H in (4,6,9,12,18):
    pts=list(product(range(H),repeat=3))
    cap=H//3
    def dist(x,y):
        return max(min(abs(i-j),H-abs(i-j)) for i,j in zip(x,y))
    for trial in range(8):
        e={rng.choice(pts):Q(rng.randrange(1,45),20) for j in range(trial)}
        R={}
        for x in pts:
            mass=Counter()
            for p,v in e.items():
                mass[dist(x,p)]+=v
            val=mass[0]
            r=1
            for j in range(1,cap+1):
                val+=mass[j]
                if j*val>1:
                    break
                r=j
            R[x]=r
        for x in pts:
            for i in range(3):
                y=x[:i]+((x[i]+1)%H,)+x[i+1:]
                assert abs(R[x]-R[y])<=1
                counts["scale_lipschitz"]+=1
        assigned=Counter()
        chosen=[]
        for x,r in sorted(R.items(),key=lambda v:v[1]):
            if r==cap:
                continue
            near=next((p for p in chosen if dist(x,p)<=r+R[p]+2),None)
            if near is None:
                chosen.append(x)
                near=x
            assigned[near]+=Q(1,r**4)
        for p,c in assigned.items():
            assert c*(R[p]+1) <= 5000
            assert (R[p]+1)*sum(v for y,v in e.items() if dist(p,y)<=R[p]+1)>1
        assert sum(Q(1,R[p]+1) for p in chosen) <= sum(e.values())
        counts["mass_packing"]+=1
print(dict(counts))
