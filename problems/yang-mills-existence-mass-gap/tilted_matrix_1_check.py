"""Exact rational tests of the cyclic thermal crossing form."""
from fractions import Fraction as F
from random import Random

def mul(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def comm(A,B):
    X,Y=mul(A,B),mul(B,A)
    return [[x-y for x,y in zip(a,b)] for a,b in zip(X,Y)]
def tr(A):
    return sum(row[i] for i,row in enumerate(A))
def T(A):
    return list(zip(*A))

rng=Random(21864)
count=0
for n in range(2,6):
    for q in range(30):
        def random_mat():
            return [[rng.randint(-2,2) for _ in range(n)] for _ in range(n)]
        A,B=random_mat(),random_mat()
        def smear(A):
            return [[F(x)*(2+(-1)**(i-j if i>=j else j-i)) for j,x in enumerate(row)]
                    for i,row in enumerate(A)]
        D=comm(smear(A),B)
        R=comm(smear(T(A)),T(B))
        assert R==[[-x for x in row] for row in T(D)]
        heat=[[F(int(i==j),2**(2*i)) for j in range(n)] for i in range(n)]
        value=tr(mul(mul(heat,R),mul(heat,D)))
        norm=sum(x*x*F(1,2**(2*(i+j))) for i,row in enumerate(D)
                 for j,x in enumerate(row))
        assert value==-norm
        if norm:
            count+=1
# Without the reversed order in the adjoint trace a nonzero upper
# triangular commutator can have vanishing square trace.
A=[[1,0],[0,0]]; B=[[0,1],[0,0]]
D=comm(A,B)
assert tr(mul(D,D))==0 and tr(mul(T(D),D))==1
assert F(6,5)**2<F(3,2)
assert (F(6,5)-F(5,6))/2>F(1,8)
print(count,'nonzero exact crossing squares, nilpotent control, ellipse constants')
