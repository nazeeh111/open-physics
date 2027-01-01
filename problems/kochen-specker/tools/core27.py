"""Gram checks for three nine-element latitude circles, using Q(2cos(20 degrees))."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
if not __debug__:raise SystemExit("Assertions required.")
# x=2cos(pi/9) has irreducible polynomial x^3-3x-1.
# Each polynomial is a coefficient triple in the basis 1,x,x^2.
zero=(0,0,0);one=(1,0,0);two=(2,0,0);x=(0,1,0)
def plus(a,b):return tuple(s+t for s,t in zip(a,b))
def neg(a):return tuple(-s for s in a)
def times(a,b):
    u=[0]*5
    for i,s in enumerate(a):
        for j,t in enumerate(b):u[i+j]+=s*t
    for k in [4,3]:
        u[k-2]+=3*u[k]
        u[k-3]+=u[k]
    return tuple(u[:3])
def inverse(a):
    # Solve a b = 1 by rational linear equations.
    c=[times(a,v) for v in (one,x,(0,0,1))]
    rows=[list(map(F,row)) for row in zip(*c,one)]
    for i in range(3):
        j=next(j for j in range(i,3) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        rows[i]=[t/rows[i][i] for t in rows[i]]
        for j in range(3):
            if j==i:continue
            rows[j]=[s-rows[j][i]*t for s,t in zip(rows[j],rows[i])]
    v=tuple(r[3] for r in rows)
    assert times(a,v)==one
    return v
cc=[two,x]
for i in range(2,19):cc.append(plus(times(x,cc[i-1]),neg(cc[i-2])))
assert cc[18]==two and cc[9]==neg(two)
cs=[tuple(F(s,2) for s in v) for v in cc]
offsets=[0,5,11]
def height_product(a,b):
    if a!=b:return neg(cs[(offsets[a]-offsets[b])%18])
    r,s=sorted({0,1,2}-{a})
    return times(times(height_product(a,r),height_product(a,s)),inverse(height_product(r,s)))
def inner(i,j):
    a,u=divmod(i,9);b,v=divmod(j,9)
    return plus(cs[(offsets[a]-offsets[b]+2*(u-v))%18],height_product(a,b))
E=set()
for i,j in combinations(range(27),2):
    p=inner(i,j)
    assert p==inner(j,i)
    assert times(inner(i,i),inner(j,j))!=times(p,p)
    if p==zero:E.add((i,j))
T={u for u in combinations(range(27),3) if set(combinations(u,2))<=E}
assert len(E)==54 and len(T)==18
assert all(sum(i in t for t in T)==2 for i in range(27))
assert all(sum(i<9 for i in t)==1 for t in T)
assert not any(j<9 for i,j in E)
bits=''.join(str(int((i,j) in E)) for j in range(27) for i in range(j))
bits+='0'*(-len(bits)%6)
print(chr(90)+''.join(chr(63+int(bits[k:k+6],2)) for k in range(0,len(bits),6)))
print('27 distinct rays, 54 pairs, 18 triples. Every ray lies in two triples. The first orbit colours the system.')
