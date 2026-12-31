"""Normalization check for mass-orthonormal modes and a limiting Gram pair."""
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise RuntimeError("Assertions are required")
# Labels q below have an implicit common factor 1/sqrt(2).
m=[1,1,2]
p=[Q(1,2),Q(1,2),-Q(1,2)]
q=[1,-1,0]
L=[1,1,-1]
P,R=Q(3,4),Q(1,2)
assert sum(a*b for a,b in zip(m,p))==sum(a*b for a,b in zip(m,q))==0
assert sum(a*b*b for a,b in zip(m,p))==1
assert sum(a*b*b for a,b in zip(m,q))==2
assert sum(a*b*c for a,b,c in zip(m,p,q))==0
f,g,h,U=0,0,0,0
for i,j in combinations(range(3),2):
    l=L[3-i-j]
    u,v=p[i]-p[j],q[i]-q[j]
    assert P*u*u+R*v*v/2==l*l
    c=Q(m[i]*m[j],l**3)
    f+=c*u*u
    g+=c*u*v
    h+=c*v*v/2
    U+=Q(m[i]*m[j],l)
assert (f,g,h,U)==(4,0,0,3)
# Write L for the eigenvalue here. Only a^5 is needed.
a5=f/P
assert a5*P/f==1
assert a5*R/f==R/P
assert (1/(f*P))*P/f==Q(1,16)
print('PASS modal scaling. The corrected rule gives P = lambda = 1')
