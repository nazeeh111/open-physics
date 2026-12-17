"""Independent finite identities in the gauge response argument. No dependencies."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def quat(a,b):
    w,x,y,z=a
    W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X, w*Z+x*Y-y*X+z*W)


def adj(a):
    return (a[0],-a[1],-a[2],-a[3])


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def average_product():
    # The signed quaternion units reproduce Haar integrals of degree <=2.
    # At a single square this suffices for the multilinear cubic coefficient.
    basis=[tuple(int(j==i) for i in range(4)) for j in range(4)]
    signed=[tuple(s*t for t in e) for e in basis for s in (-1,1)]
    for i,j in product(range(4),repeat=2):
        assert sum(e[i]*e[j] for e in signed)==2*int(i==j)
    scores=((3,2,-1,4),(2,2,1,-1),(5,-3,1,-2))
    H=(1,-1,1,1)  # actual holonomy H/2 has unit norm
    total=[0]*4
    count=0
    for a,b,c in product(signed,repeat=3):
        f=prod(dot(y,x) for y,x in zip(scores,(a,b,c)))
        if not f:
            continue
        tail=quat(adj(c),quat(adj(b),adj(a)))
        for g in signed:
            hol=quat(g,quat(H,adj(g)))
            out=quat(hol,tail)
            total=[x+f*y for x,y in zip(total,out)]
            count+=1
    pred=quat(adj(scores[2]),quat(adj(scores[1]),adj(scores[0])))
    assert [Q(x,2*8**4) for x in total]==[Q(H[0]*v,2*4**3) for v in pred]
    # Gaussian second norm of the tensor is its sum over basis triples.
    s=0
    for a,b,c in product(basis,repeat=3):
        t=quat(adj(c),quat(adj(b),adj(a)))
        s+=dot(t,t)
    assert Q(s,4**6)==Q(1,64)
    assert Q(s*4,4**6)==Q(1,16)
    assert Q(s*4,4**6*2*4)==Q(1,128)
    print('exact quaternion products',count,'and 64 cubic tensor entries')


def signs(a):
    return {z:prod((1+v*x)/2 for x,v in zip(z,a))
            for z in product((-1,1),repeat=len(a))}


def tv(P,Q0):
    return sum(abs(P[z]-Q0[z]) for z in P)/2


def sign_channels():
    # A finite mixture, including dependent Bernoulli marginals after mixing.
    for n in range(2,7):
        values=[tuple(Q((i+2*j)%7-3,6) for i in range(n)) for j in range(5)]
        P=[signs(a) for a in values]
        M={z:sum(p[z] for p in P)/len(P) for z in P[0]}
        assert sum(M.values())==1
        to_mix=sum(tv(M,p) for p in P)/len(P)
        pair=sum(tv(p,q) for p,q in product(P,repeat=2))/len(P)**2
        assert pair<=2*to_mix
        for p,q in product(P,repeat=2):
            # Test character bounds in an exact finite group.
            for j in range(n):
                assert abs(sum(z[j]*(p[z]-q[z]) for z in p))<=2*tv(p,q)
    print('exact mixture and product-sign constraints for 2 through 6 faces')


def two_copy():
    # A four-cycle with a cut and fixed exterior spins. The switch and
    # coefficient positivity do not need the Lie algebra assumption.
    V=list(product((-1,1),repeat=4))
    edges=((0,1),(1,2),(2,3),(3,0))
    def weight(x):
        return prod(1+Q(i+1,13)*x[u]*x[v] for i,(u,v) in enumerate(edges))
    def full(x):
        return weight(x)*(1+Q(1,3)*x[2])*(1-Q(1,5)*x[3])
    Zf=sum(full(x) for x in V)
    Zb=sum(weight(x) for x in V)
    diff=sum(x[0]*x[1]*(full(x)/Zf-weight(x)/Zb) for x in V)
    # Exhaust all activation patterns by polynomial sums on a two-sample space.
    # Active bonds 1 or 3 are necessary for connection to boundary vertices 2,3.
    total=Q(0)
    isolated=Q(0)
    for x,y in product(V,repeat=2):
        prod_weights=[(1+Q(i+1,13)*x[u]*x[v])*(1+Q(i+1,13)*y[u]*y[v])
                      for i,(u,v) in enumerate(edges)]
        constants=[(1-Q(i+1,13))**2 for i in range(4)]
        f=(x[0]*x[1]-y[0]*y[1])*(1+Q(1,3)*x[2])*(1-Q(1,5)*x[3])
        total+=f*prod(prod_weights)
        isolated+=f*prod(prod_weights[i] if i in (0,2) else constants[i] for i in range(4))
    assert total/(Zf*Zb)==diff and isolated==0 and diff!=0
    print('exact two-copy cancellation on a four-cycle with unequal exterior fields')


if __name__=='__main__':
    average_product()
    sign_channels()
    two_copy()
