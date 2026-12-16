"""Exact controls for the two diagonal crossings and adjoint-pair sign."""
from fractions import Fraction as F
from itertools import product

def dist(u,L):
    return min(u%L, (-u)%L)

def mul(a,b):
    return [[sum(u*v for u,v in zip(r,c)) for c in zip(*b)] for r in a]

def trans(a):
    return list(zip(*a))

def comm(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(mul(a,b),mul(b,a))]

def trace(a):
    return sum(a[i][i] for i in range(len(a)))

if __name__=="__main__":
    n = 0
    for L,d in ((8,1),(9,1),(24,3),(32,2)):
        for i,j,k in product(range(-2,3),repeat=3):
            h,l,v=F(i*d,32),F(j*d,32),F(k*d,64)
            for sign in (-1,1):
                u = [d+h+l+sign*(h-l),0,d+sign*(F(L,2)+v),sign*F(L,2)]
                assert min(dist(u[r]-u[s],L) for r in range(4) for s in range(r)) >= F(d,2)
                n+=1
    A,B=[[0,1],[2,1]],[[3,0],[1,2]]
    D=comm(A,B)
    Q=comm(trans(A),trans(B))
    for q in range(1,12):
        W=[[1,0],[0,F(1,q)]]
        assert trace(mul(mul(W,Q),mul(W,D))) == -sum(
           D[i][j]**2 * W[i][i]*W[j][j] for i,j in product(range(2),repeat=2))
    print(n,"diagonal gaps and 11 weighted commutator signs passed")
