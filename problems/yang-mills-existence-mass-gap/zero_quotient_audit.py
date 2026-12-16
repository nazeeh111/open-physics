"""Rooted Gaussian and harmonic-mode checks at fixed lattice size."""
from fractions import Fraction as F
from itertools import product
from math import sin, pi, sqrt


def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]
                 for i in range(3))


def norm2(a):
    return sum(x*x for x in a)


charts=gauss=curls=0
for side,D in product(range(3,10),(3,8,10,14)):
    K=side**3
    m=3*K*D
    ell=(K-1)*D
    target=m-ell
    assert (3*K-(K-1))+(K-1)-3*K==0
    assert ell-m==-target
    assert target==2*K*D+D
    assert target-3*D==2*D*(K-1)
    charts+=1
    for s in range(1,7):
        base=((1,s,2),(3,-s,s),(s,5,1))
        total=sum(norm2(cross(base[i],base[j])) for i,j in ((0,1),(0,2),(1,2)))
        assert F(total*side**2,2*K)==F(total,2*side)
        # With K equal to side^3, dilation u=sqrt(side) v costs 1/side.
        gauss+=1
    if D!=3:
        continue
    def values(x,i,c):
        return ((x[0]+i+2*c)*(x[1]-x[0]+1)+(x[2]+c)**2)%13
    for i,j,c in product(range(3),repeat=3):
        if i>=j:
            continue
        summation=0
        for x in product(range(side),repeat=3):
            def shift(k):
                return tuple((x[z]+int(z==k))%side for z in range(3))
            summation+=values(shift(i),j,c)-values(x,j,c)
            summation-=values(shift(j),i,c)-values(x,i,c)
        assert summation==0
        curls+=1
# Single nonidentity central SU(2) link. Ad sees no change but all incident
# plaquettes have chord length 2, not zero.
def central_edge(x,d):
    return -1 if x==(0,0,0) and d==0 else 1
nonflat=0
for side in range(3,10):
    plaquettes=[]
    for x in product(range(side),repeat=3):
        def shift(d):
            return tuple((x[k]+int(k==d))%side for k in range(3))
        for i,j in ((0,1),(0,2),(1,2)):
            plaquettes.append(central_edge(x,i)*central_edge(shift(i),j)*
                              central_edge(shift(j),i)*central_edge(x,j))
    assert sum((v-1)**2 for v in plaquettes)==16
    assert all(v*v==1 for v in plaquettes)
    nonflat+=1
print(charts,"rooted dimensions,",gauss,"zero-mode normalizations,",curls,
      "periodic cross terms,",nonflat,"nonflat central configurations")
