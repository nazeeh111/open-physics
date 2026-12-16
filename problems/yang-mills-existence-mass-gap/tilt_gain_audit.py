"""Independent finite controls for the spatial-tilt thermal gain argument."""
from fractions import Fraction as F
from itertools import product
from math import prod


def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*b)) for row in a)


def add(a,b,sign=1):
    return tuple(tuple(x+sign*y for x,y in zip(row,col)) for row,col in zip(a,b))


def comm(a,b):
    return add(mul(a,b),mul(b,a),-1)


def tensor(a,b):
    return tuple(tuple(x*y for x in row for y in col) for row in a for col in b)


def inv(a):
    (x,y),(z,w)=a
    return tuple(tuple(F(u,x*w-y*z) for u in row) for row in ((w,-y),(-z,x)))


def sandwich(a,h,ainv=None):
    ai=ainv or inv(a)
    return mul(ai,mul(comm(a,comm(h,a)),ai))


one=((1,0),(0,1))
cases=bad=0
for p,q,r,e in product(range(2,6),range(2,7),(-1,1),range(1,5)):
    h=((0,0),(0,e))
    g=((1,-1),(-1,1))
    a=((p,r),(r,p+1))
    b=((q+1,1),(1,q))
    joint=add(tensor(h,one),tensor(one,g))
    ab=tensor(a,b)
    abi=tensor(inv(a),inv(b))
    target=add(tensor(sandwich(a,h),one),tensor(one,sandwich(b,g)))
    assert sandwich(ab,joint,abi)==target
    interacting=add(joint,tensor(h,g))
    bad+=int(sandwich(ab,interacting,abi)!=target)
    cases+=1
assert bad==cases

# Two correlated input noise bits, uniform independent signal and output equal XOR.
# Shannon subadditivity for noise is exactly MI superadditivity here.
# Compare exponentials at total count times the entropy.
def counts(xs):
    return prod(v**v for v in xs)


info=nonproduct=0
for a,b,c,d in product(range(5),repeat=4):
    n=a+b+c+d
    if not n:
        continue
    lhs=counts((a,b,c,d))*n**n
    rhs=counts((a+b,c+d))*counts((a+c,b+d))
    assert lhs>=rhs
    assert (lhs>rhs)==(a*d!=b*c)
    info+=1
    nonproduct+=int(lhs>rhs)

# An alternating finite control on liminf of a difference.
x=(3,7)
y=(0,6)
assert min(u-v for u,v in zip(x,y))<min(x)-min(y)

tiles=0
for p,l,k in product(range(4,1025,4),range(2,27,2),range(2,12)):
    if l*k>p:
        continue
    d=0
    while l*k*(2**(d+1))<=p:
        d+=1
    init=p//(l*2**d)
    assert k<=init<2*k
    side=init*l
    for _ in range(d):
        assert side<=p//2
        side*=2
    assert (k-1)*p<=k*side<=k*p
    tiles+=1
print(cases,"sandwich identities and",bad,"interaction controls,",info,
      "binary information tests with",nonproduct,"strict gains,",tiles,
      "fill ratios and one strict difference-of-liminfs test")
