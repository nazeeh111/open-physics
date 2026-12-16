"""Finite controls for the conditional tilted identities; standard library only."""
from fractions import Fraction as Q
from itertools import product

states=list(product(range(2),repeat=5))
mu={x:Q(1+sum((j+1)*x[j]*x[(j+1)%5] for j in range(5))) for x in states}
mu={x:p/sum(mu.values()) for x,p in mu.items()}
d={x:[Q(1+j+x[j]+2*x[(j+1)%5],10) for j in range(5)] for x in states}
def L0(x):
    return 2+sum(1/y for y in d[x])
def L1(x):
    return (3+x[0]*x[2])*sum(d[x])

n=bad=0
for a,b in ((2,-1),(-3,2),(-2,-3),(0,1),(1,0),(0,0)):
    w={x:L0(x)**a*L1(x)**b for x in states}
    den=sum(mu[x]*w[x] for x in states)
    nu={x:mu[x]*w[x]/den for x in states}
    for mask in states[1:]:
        edges={i for i in range(5) if mask[i] or mask[i-1]}
        groups={}
        for x in states:
            groups.setdefault(tuple(x[i] for i in range(5) if i not in edges),[]).append(x)
        f={}
        for x in states:
            f[x]=Q(1)
            for i,m in enumerate(mask):
                if m:
                    f[x]/=d[x][i]
        left=sum(nu[x]*f[x] for x in states)
        right=err=Q(0)
        for xs in groups.values():
            denx=sum(mu[x] for x in xs)
            for orig in xs:
                numerator=sum(mu[x]*w[x]*f[x] for x in xs)/denx
                right+=nu[orig]*numerator/w[orig]
                err+=nu[orig]*numerator/den
                for i in range(5):
                    disp=max(d[x][i] for x in xs)
                    if mask[i]:
                        assert disp==max(d[x][i] for x in states)
                    assert disp>=d[orig][i]
        assert left==right
        bad+=left!=err
        n+=1

# For any power theta>0 and radius C*l, iteration of a contraction
# c<1 against polynomial neighborhood growth is uniformly summable.
for c in (Q(1,2),Q(1,3),Q(2,3),Q(3,4)):
    bound=(1+11*c+11*c**2+c**3)/(1-c)**5
    partial=sum(c**j*(j+1)**4 for j in range(120))
    assert 0<bound-partial<bound/10**8
print(n,"exact changes of measure;",bad,"global-normalizer failures; four iteration controls")
