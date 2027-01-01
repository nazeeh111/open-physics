"""Construct the rigid 20-ray control by the perpendicularities in TWENTY.md.

A tuple stores the coefficients of 1,t,t^2,t^3 in Z[t]/(t^4+2t^2-1).
The independent checker uses a tower of quadratic fields.
"""
from itertools import combinations
from functools import reduce
def add(a,b):
    return tuple(v+w for v,w in zip(a,b))
def product(a,b):
    p=[0]*7
    for i,u in enumerate(a):
        for j,v in enumerate(b):p[i+j]+=u*v
    for i in (6,5,4):
        p[i-4]+=p[i];p[i-2]-=2*p[i]
    return tuple(p[:4])
def neg(a):return tuple(-x for x in a)
def example():
    z=(0,0,0,0);one=(1,0,0,0);t=(0,1,0,0);b=add(one,product(t,t))
    V={0:(one,z,z),1:(z,one,z),2:(z,z,one),3:(z,one,t),4:(z,neg(t),one),
       5:(b,z,one),6:(one,z,neg(b)),11:(one,t,z),12:(neg(t),one,z)}
    for i,j,k in [(7,3,11),(9,5,11),(8,3,7),(10,5,9),(13,4,6),(14,4,13),
                  (15,6,13),(16,12,14),(17,3,12),(18,14,16),(19,8,10)]:
        x,y=V[j],V[k]
        V[i]=tuple(add(product(x[u-2],y[u-1]),neg(product(y[u-2],x[u-1]))) for u in range(3))
    rows=[V[i] for i in range(20)]
    E=[(i,j) for i,j in combinations(range(20),2) if reduce(add,map(product,rows[i],rows[j]))==z]
    return dict(rays=rows,edges=E)
