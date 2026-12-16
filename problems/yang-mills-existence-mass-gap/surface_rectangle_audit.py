"""Exact swap weights and logarithmic information tests for a finite alphabet."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import log

space = list(product((0, 1), repeat=4))
# One cyclic interval of length two and two singletons.
tiles = ((3, 0), (1,), (2,))
def bits(x, a):
    return tuple(x[j] for j in a)
def wt(x):
    return 2**sum(x) * 3**sum(x[j]*x[j-1] for j in range(4)) + (sum(x)==2)
def tilt(x, i):
    a,b = [j for j in range(4) if j not in tiles[i]][:2]
    return ((1-x[a]) if i == 0 else 1+((i+3)*x[a]+x[b])%7)
def swap(z):
    x,*ys = map(list,z)
    for y,a in zip(ys, tiles):
        for j in a:
            x[j],y[j] = y[j],x[j]
    return tuple(tuple(v) for v in (x,*ys))
def weight(z):
    a = wt(z[0])
    for i,v in enumerate(z[1:]):
        a *= wt(v)*tilt(v,i)
    return a
def isol(x,a):
    return wt(tuple(b if j in a else 0 for j,b in enumerate(x)))
def interaction(z):
    p = Q(wt(z[0])*wt((0,)*4)**(len(tiles)-1),1)
    for x,a in zip(z[1:],tiles):
        p /= isol(z[0],a)
        p *= Q(wt(x)*wt((0,)*4), isol(x,a)*isol(x,set(range(4))-set(a)))
    return p
targets = [defaultdict(int) for a in tiles]
for i,a in enumerate(tiles):
    for x in space:
        targets[i][bits(x,a)] += wt(x)*tilt(x,i)
obs = defaultdict(int)
joint = total = failures = 0
for z in product(space, repeat=4):
    zp = swap(z)
    assert swap(zp)==z
    x = zp[0]
    p,q = weight(z), weight(zp)
    assert (p==0)==(q==0)
    if not p:
        continue
    assert Q(p,q) == interaction(z)/interaction(zp)
    # A tilt depending on the part being swapped would spoil the identity.
    failures += (1+z[1][0]) != (1+zp[1][0])
    obs[x] += p
    total += p
    joint += p*log(p/q)
base = sum(map(wt,space))
marginal = 0.0
for x in space:
    target = base
    for i,a in enumerate(tiles):
        target *= targets[i][bits(x,a)]
    assert obs[x] == target
    marginal += obs[x]*log(obs[x]*base/(total*wt(x)))
assert 0 < marginal < joint and failures
print("assemblies",len(space)**4,"spoiled-tilt controls",failures)
print("projected versus joint entropy",marginal/total,joint/total)
# Conditional product mixture identity. Independent tile labels, each with
# probability of the rare label 1/257. Dependence would break factorization.
def dkl(p,q):
    return sum(float(x)*log(x/y) for x,y in zip(p,q) if x)
def factors(x,i):
    return [Q(x,257),Q(257-x,257)] if i else [Q(x,37),Q(37-x,37)]
def tensor(t,u):
    return tuple(x*y for x in t for y in u)
v = (Q(1,257),Q(256,257))
laws = ((factors(6,0),factors(17,0)),(factors(253,1),factors(5,1)))
av = [tuple(v[0]*p+v[1]*q for p,q in zip(*l)) for l in laws]
mi = sum(float(v[i])*dkl(l[i],a) for l,a in zip(laws,av) for i in range(2))
target = (Q(3,10),Q(1,10),Q(2,10),Q(4,10))
conditioned = sum(float(v[i]*v[j])*dkl(tensor(laws[0][i],laws[1][j]),target)
                  for i,j in product(range(2),repeat=2))
predicted = mi+dkl(tensor(*av),target)
assert abs(conditioned-predicted)<1e-14
linked = sum(float(v[i])*dkl(tensor(laws[0][i],laws[1][i]),target) for i in range(2))
assert abs(linked-predicted)>1e-6
print("conditional chain rule error",abs(conditioned-predicted))
print("linked-label discrepancy",abs(linked-predicted))
