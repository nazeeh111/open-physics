"""Local-gauge and cover-geometry checks for common Wilson observations."""
from itertools import combinations
from fractions import Fraction as F
from math import comb

zero=(0,0,0,0)
dirs=range(4)
def step(x,i,d=1):
    y=list(x); y[i]+=d
    return tuple(y)
endpoint=step(zero,0)
star={step(v,i,d) for v in (zero,endpoint) for i in dirs for d in (-1,1)}
assert zero in star and endpoint in star
near={(x,i) for v in star for i in dirs for x in (v,step(v,i,-1))}
edge=(zero,0)
def endpoints(link):
    x,i=link
    return x,step(x,i)
def connected_links(edges):
    verts={zero,endpoint}
    for _ in range(len(edges)):
        for e in edges:
            if verts.intersection(endpoints(e)):
                verts.update(endpoints(e))
    return verts
def extra_fixed(j):
    total=bad=0
    for S in combinations(near-{edge},j):
        vertices=connected_links(S)
        bad+=len(vertices-star)>=2
        total+=1
    return total,bad
def parity(S):
    odd=set()
    for e in S:
        for x in endpoints(e):
            if x in star:
                odd.symmetric_difference_update([x])
    return not odd
tests=extra_fixed(1),extra_fixed(2)
assert all(not b for n,b in tests)
# A path through two distinct fixed outer neighbors would invalidate
# the forest cancellation if only the two endpoints were integrated.
wrong=sum(len(connected_links(pair)-{zero,endpoint})>=2
          for pair in combinations(near-{edge},2)
          if all({zero,endpoint}.intersection(endpoints(e)) for e in pair))
assert wrong>0
# Degree-three nontrivial binary-gauge terms are exactly the six
# elementary square completions, even with all exterior gauges fixed.
squares=sum(parity([edge,*triple]) for triple in combinations(near-{edge},3))
assert squares==6
# Every simple path in radius floor(N/4) projects injectively because
# all lifted base times differ by less than N inside the enlarged ball.
controls=0
for N in range(24,801):
    r=N//4
    assert 2*(r+1)<N
    assert len({z%N for z in range(-r-1,r+2)})==2*r+3
    # Integral from A b² of (C b / sqrt s)^(r+1), C/sqrt A=1/2.
    val=F(2,r-1)*F(1,2)**(r+1)
    assert 0<val<=F(1,2)**r
    controls+=1
print(tests,"forest subsets;",wrong,"failures with insufficient gauge depth;",
      squares,"square completions and",controls,"cover integral controls")
