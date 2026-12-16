"""Exact paired collar rotations in a nontrivial transported real plane."""
from fractions import Fraction as F
from itertools import product

def turn(c,s,x,y):
    return tuple(c*a+s*b for a,b in zip(x,y)),tuple(-s*a+c*b for a,b in zip(x,y))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def transport(x):
    a,b=x
    return ((3*a+4*b)/5,(-4*a+3*b)/5)
def cost(x,y):
    return dot(x,x)+dot(y,y)-2*dot(x,transport(y))

def test():
    angles=[(F(1),F(0)),(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(0),F(1))]
    v=[(F(1),F(0)),(F(2),F(-1,2)),(F(1,4),F(7,2))]
    passed=wrong=0
    for (c,s),(d,t),r,w,x,y in product(angles,angles,v,v,v,v):
        def calc(a,b):
            R,Z=turn(c,s,a,x)
            W,Y=turn(d,t,b,y)
            assert dot(R,R)+dot(Z,Z)==dot(a,a)+dot(x,x)
            assert c!=0 or R==x
            return cost(R,W)+cost(Z,Y)-cost(a,b)-cost(x,y)
        u=calc(r,w)
        v2=calc(tuple(-a for a in r),tuple(-b for b in w))
        main=2*(1-c*d-s*t)*(dot(r,transport(w))+dot(x,transport(y)))
        assert u+v2==2*main
        assert 2*(1-c*d-s*t)==(c-d)**2+(s-t)**2
        wrong+=u!=main
        passed+=1
    print('paired rotations and failures without centered average',passed,wrong)
    for n in range(1,201):
        # Scalar determinant terms with four identical direction blocks.
        assert n-(-n)-2*n==0
        assert n-(-n)-n!=0
    print('normalization counts',200)

if __name__=='__main__': test()
