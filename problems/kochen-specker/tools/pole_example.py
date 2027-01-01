"""Count the equator incidences in the exact witness and test the short-path bound."""
from pole_check import *
from check import upper
from pathlib import Path
import json
from fractions import Fraction as F
from itertools import combinations
W=json.loads(Path('cert/upper.json').read_text())
upper(W)
V=W['rays']
assert (0,1,0) in map(tuple,V)
v=V.index([0,1,0])
def inner(i,j):return sum(a*b for a,b in zip(V[i],V[j]))
E={i for i in range(len(V)) if not inner(v,i)}
T={frozenset(u) for u in combinations(range(len(V)),3) if all(inner(i,j)==0 for i,j in combinations(u,2))}
assert sum(v in B for B in T)==3
miss=[B for B in T if not B&E]
assert len(miss)==4
p=sorted((F(inner(v,i)**2,inner(i,i)) for i in miss[0]),reverse=True)
assert p==[F(1,2),F(1,3),F(1,6)]
assert len(set.union(*(set(B) for B in miss)))==12
print('Pole',v,'equator',sorted(E),'four bases',sorted(sorted(B) for B in miss))
print('Vertical fractions',*p)
r=[1-2*t for t in p]
x,y=r[0]/r[1],r[1]/r[2]
assert x==0 and y==F(1,2)
valid={q for A in MOVES for _,_,q,_,_ in A if not sum(c*x**i*y**j for i,j,c in q)}
cost=[min(map(sum,costs(i,graph(i,valid),6))) for i in range(3)]
assert cost==[0,0,6]
print('Additional rays on one of each complementary pair cost at least',cost)
print('The last pair requires at least 12 beyond the initial 19.')
