"""Small exact regression checks for the estimates in quadratic.md."""
from fractions import Fraction as F
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proofs'))
from moments import PHI,derive,Model,dot
def slopes(d):
    return [sum(abs(sum(q*u**(k//512)*v**(k%512) for k,q in derive(y,d).items())) for y in PHI)
        for u,v in [(0,0),(1,0),(0,1)]]
assert slopes(0)==[8,8,10] and slopes(1)==[8,10,8]
m=Model()
for k,(basis,P) in m.nodes.items():
    assert all(dot(u,u)<=3 for u in basis)
    assert all(not dot(u,v) for j,u in enumerate(basis) for v in basis[j+1:])
    assert k not in P and all(v>=0 for v in P.values()) and sum(P.values())<=1
j=F(3,100)
assert 96**2/j+1152<310000
assert 6*96**3/j**2+3*96*1152/j<6*10**9
assert 18*310000 +2*21000+864**2<7*10**6
assert 18*6*10**9+2*250000+3*864*21000<3*10**11
r=F(1,10**19)
p=F(1,10**9)
assert 25*(F(4,10**25)+8*7*10**6*r)<p
assert F(1,10000)-2*3*10**11*r-21000*p>F(5,10**5)
assert 5*F(1,10**5)*r/2>F(4,10**25)
print('Verified 468 knot bounds, both derivative triples and the nonlinear margin')
