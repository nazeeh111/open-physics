"""Exact finite paired expansion with an explicitly signed input."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

space=list(product((0,1),repeat=4))
K=Q(4)  # K=exp(2 epsilon), deliberately not optimized.

def gas(x):
    # One signed summand changes the ratio when either remote input changes.
    a,b,c,d=x
    return Q(32+2*a+b+2*c-d-4*a*d+3*b*c-5*a*b*c*d,32)
def additive(x):
    return Q(10+2*x[1]*x[3],10)

@lru_cache(None)
def terms(ref,x):
    # References for the two free coordinates are zero. Reveal exterior a,
    # frozen b, free c and d in order. Distance is linear site distance.
    def inc(i,r):
        y=list(ref)
        for j in range(i):
            if i-j<=r:
                y[j]=x[j]
        g0=gas(y)
        y[i]=x[i]
        return gas(y)/g0
    base=gas(ref)*inc(0,0)*inc(1,1)
    vals=(inc(2,1),inc(2,2)/inc(2,1),inc(3,1),
          inc(3,3)/inc(3,1),additive(x))
    w=base
    for v in vals:
        assert Q(1,2)<=v<=2
        w*=v
    assert w==gas(x)*additive(x)
    return base,vals

reads=((1,2),(0,1,2),(2,3),(0,1,2,3),(1,3))
def factors(ref,x,y):
    b,u=terms(ref,x)
    c,v=terms(ref,y)
    return b*c,tuple(K*p*q-1 for p,q in zip(u,v))

def swap(x,y,block):
    return tuple(y[i] if i in block else x[i] for i in range(4))
def flip(x,k):
    return tuple(a^(i==k) for i,a in enumerate(x))

def product_weight(base,vals,act):
    w=base/K**len(vals)
    for t in act:
        w*=vals[t]
    return w

counts=flips=free=broken=0
for x,y in product(space,repeat=2):
    ref=(min(x[0],y[0]),min(x[1],y[1]),0,0)
    base,vals=factors(ref,x,y)
    assert min(vals)>=0
    total=Q()
    for mask in product((0,1),repeat=len(vals)):
        act=[i for i,m in enumerate(mask) if m]
        w=product_weight(base,vals,act)
        total+=w
        block={0,1}  # retain first two together, plus all active reads.
        for i in act:
            block.update(reads[i])
        X,Y=swap(x,y,block),swap(y,x,block)
        b0,v0=factors(ref,X,Y)
        assert product_weight(b0,v0,act)==w
        flips+=1
        for k in set(range(4))-block:
            b1,v1=factors(ref,flip(x,k),y)
            assert product_weight(b1,v1,act)==w
            free+=1
            # Keeping the original gas after an inactive label would
            # leave a spurious dependence on the still free links.
            if not act and gas(x)!=gas(flip(x,k)):
                broken+=1
    assert total==gas(x)*gas(y)*additive(x)*additive(y)
    counts+=1
assert broken
print("paired data",counts,"component flips",flips)
print("free-coordinate checks",free,"inactive-label negative controls",broken)
