"""Second 23-ray verification. Use the single variable z with z^2=2r."""
from fractions import Fraction as F
from itertools import combinations,product
import json
from pathlib import Path
if not __debug__:raise SystemExit("Assertions required")
def f(z):return z**12-312*z**8+64*z**6+912*z**4-512
a,b=F(9080317930487,10**13),F(9080317930488,10**13)
assert f(a)<0<f(b) and 3648*a**3>2496*b**7
assert F(41226,10**5)<a*a/2<b*b/2<F(41227,10**5)
c,d=F(173205080756887,10**14),F(173205080756888,10**14)
assert c*c<3<d*d
for _ in range(120):
    mid=(a+b)/2
    if f(mid)>0:b=mid
    else:a=mid
    mid=(c+d)/2
    if mid*mid>3:d=mid
    else:c=mid
assert f(a)<0<f(b) and c*c<3<d*d
def expand(order,v):
    u=[0]*24
    for (i,j,k),w in zip(order,v):
        assert type(w)==int
        u[12*k+2*i+j]+=w*2**(5-i)
    return u
def mult(a,b):
    v=[[0]*23 for _ in range(2)]
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[(i//12)^(j//12)][i%12+j%12]+=x*y*(3 if i>=12 and j>=12 else 1)
    for u in v:
        for i in range(22,11,-1):
            u[i-4]+=312*u[i];u[i-6]-=64*u[i]
            u[i-8]-=912*u[i];u[i-12]+=512*u[i]
    return v[0][:12]+v[1][:12]
def subtract(A,B,u=1,v=1):return [u*i-v*j for i,j in zip(A,B)]
def inner(A,B):return list(map(sum,zip(*(mult(x,y) for x,y in zip(A,B)))))
powers=[(a**(i%12)*c**(i//12),b**(i%12)*d**(i//12)) for i in range(24)]
def interval(w):
    return sum(x*p[x<0] for x,p in zip(w,powers)),sum(x*p[x>=0] for x,p in zip(w,powers))
j=json.loads(Path('cert/split.json').read_text())
assert set(map(tuple,j['coefficient_order']))==set(product(range(6),range(2),range(2)))
V=[[expand(j['coefficient_order'],v) for v in row] for row in j['coordinates']]
assert len(V)==23 and all(len(row)==3 for row in V)
norm=[inner(v,v) for v in V]
assert all(interval(n)[0]>0 for n in norm)
E=set()
for i,k in combinations(range(23),2):
    p=inner(V[i],V[k])
    if any(p):
        l,h=interval(p);assert h<0 or l>0
    else:E.add((i,k))
    assert interval(subtract(mult(norm[i],norm[k]),mult(p,p)))[0]>0
assert E==set(map(tuple,j['edges']))
T={triple for triple in combinations(range(23),3) if all(e in E for e in combinations(triple,2))}
assert T==set(map(tuple,j['bases']))
assert (2,3,4) in T and len(E)==36 and len(T)==7
def ortho(a,b):return (min(a,b),max(a,b)) in E
for i in (2,3,4):
    M={0,1,i}
    possible=set()
    for t in T:
        for u in t:
            if all(any(ortho(x,y) for x in M) for y in set(t)-{u}):possible.add(u)
    assert any(ortho(x,y) for x,y in combinations(possible,2))
    print('Branch',i,'can force a perpendicular pair among',sorted(possible))
def assignments(I):
    if any(ortho(x,y) for x,y in combinations(I,2)):return
    t=next((t for t in T if set(t).isdisjoint(I)),None)
    if t is None:yield int(0 in I),int(1 in I)
    else:
        for z in t:yield from assignments(I|{z})
assert not any(set(t)&{0,1} for t in T)
witnesses=set()
for init in (set(),{0},{1},{0,1}):
    witnesses.update(assignments(init))
assert witnesses=={(0,0),(1,0),(0,1)}
assert norm[0]==norm[1]
l,h=interval(inner(V[0],V[1]));r,t=interval(norm[0])
assert F(788260709,10**9)<l/t<h/r<F(788260710,10**9)
print('23 lines, 36 edges, 7 bases. Cosine lies strictly between 0.788260709 and 0.788260710.')
