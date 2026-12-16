"""Exact rectangle concatenation in the binary tetrahedral group and dyadic counts."""
from itertools import product
from random import Random


def mul(a,b):
    s,x,y,z = a
    t,u,v,w = b
    p = (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v, s*v+y*t+z*u-x*w, s*w+z*t+x*v-y*u)
    assert all(t%2 == 0 for t in p)
    return tuple(t//2 for t in p)


def inv(q):
    return (q[0],-q[1],-q[2],-q[3])


def chain(*links):
    v = (2,0,0,0)
    for g in links:
        v = mul(v,g)
    return v


def rotate(g,q):
    return chain(g,q,inv(g))


group = [v for v in product(range(-2,3),repeat=4) if sum(x*x for x in v)==4]
assert len(group)==24
rng = Random(674)
mistake1 = mistake2 = 0
for _ in range(350):
    a,b,c,d,e,f,g,h,i,j,k,l = rng.choices(group,k=12)
    # horizontal pairs a,b / c,d / e,f ; vertical triples g,h,i / j,k,l
    sw = chain(a,h,inv(c),inv(g))
    se = chain(b,i,inv(d),inv(h))
    nw = chain(c,k,inv(e),inv(j))
    ne = chain(d,l,inv(f),inv(k))
    low = chain(rotate(a,se),sw)
    high = chain(rotate(c,ne),nw)
    target = chain(a,b,i,l,inv(f),inv(e),inv(j),inv(g))
    assert target == chain(low,rotate(g,high))
    mistake1 += target != chain(sw,rotate(a,se),rotate(g,high))
    mistake2 += target != chain(low,rotate(g,nw),rotate(mul(a,h),ne))
assert mistake1 > 0 and mistake2 > 0
dyadic = 0
for j in range(17):
    k = 1 << j
    colors = (k+1)*sum((2*(1 << i)+1)**2 for i in range(j+1))
    assert colors+k <= 25*k**3
    for v in (1,k,max(k//2,1)):
        assert v**3*k <= k**4
        dyadic += 1
print("350 binary tetrahedral checks,",mistake1,mistake2,"wrong products and",
      dyadic,"dyadic estimates.")
