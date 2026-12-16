"""Independent signed mode check with rational mass-shell momenta."""
from fractions import Fraction as F
from itertools import product

D=range(4)
I=range(1,4)
sig=[1,-1,-1,-1]

def e(i,j):
    return int(i==j)

def pole(a,m=F(1)):
    v=[F(i,10) for i in a]
    r=sum(t*t for t in v)
    assert r<1
    return tuple([m*(1+r)/(1-r)]+[2*m*t/(1-r) for t in v])

def pol(p,r,m=F(1)):
    return [-p[r]/m]+[e(j,r)+p[j]*p[r]/(m*(m+p[0])) for j in I]

def mode(p,s):
    # derivative divided by i.  +1 for annihilation.
    return [-sig[i]*s*p[i] for i in D]

def mixed(p,q,s,u,r,m=F(1)):
    a,b,ep=mode(p,s),mode(q,u),pol(q,r,m)
    k=[a[i]+b[i] for i in D]
    def S(i,j,l):
        return (a[i]-b[i])*(b[j]*ep[l]-b[l]*ep[j])
    def B(i,j,l):
        return (S(i,j,l)+S(j,l,i)-S(l,i,j))/2
    for i,j,l in product(D,repeat=3):
        assert B(i,j,l)==-B(j,i,l)
        assert B(i,j,l)-B(i,l,j)==S(i,j,l)
    C={(j,l):sum(sig[i]*k[i]*B(i,j,l) for i in D)
       for j,l in product(D,repeat=2)}
    for i in D:
        assert sum(sig[j]*k[j]*C[j,i] for j in D)==0
    issym=all(C[i,j]==C[j,i] for i,j in product(D,repeat=2))
    if p==q and s==-u:
        for i,j in product(I,repeat=2):
            sh=-B(i,0,j)+B(j,0,i)
            assert sh==2*p[0]*(p[i]*e(r,j)-p[j]*e(r,i))
    return issym

momenta=[pole(a) for a in [(0,0,0),(2,3,-1),(-4,0,2),(3,0,0),(1,-1,4)]]
for p in momenta:
    for j,l in product(I,repeat=2):
        S=sum(pol(p,r)[j]*(p[0]*pol(p,r)[l]+p[l]*pol(p,r)[0])
              for r in I)
        assert S==e(j,l)*p[0]
checks=0
for p,q,s,u,r in product(momenta,momenta,(-1,1),(-1,1),I):
    assert mixed(p,q,s,u,r)
    checks+=1
assert not mixed(momenta[0],pole((2,3,-1),F(2)),1,-1,2,F(2))
q=momenta[3]
# Mixed kernel of scalar pi d_i phi after restoring i^2=-1.
a,b=mode(momenta[0],1),mode(q,-1)
assert -(a[0]*b[1]+a[1]*b[0])*q[1]==-q[1]**2
print(checks,"exact mixed pairs, canonical commutators, charge and defect signs pass")
print("Unequal masses violate improvement symmetry as predicted")
