#!/usr/bin/env python3
"""Finite controls for the conditional long-side Wilson argument.
Uses S3 permutation matrices, projected to the moving summand.
The test addresses the group algebra and the axial-layer factorization.
It does not replace the Lie-group displacement estimates.
"""
from itertools import permutations, product
from math import prod

G=tuple(permutations(range(3)))
one=G[0]
def mul(g,h):
    return tuple(g[h[i]] for i in range(3))
inv={g:next(h for h in G if mul(g,h)==one) for g in G}
def word(*xs):
    g=one
    for x in xs:
        g=mul(g,x)
    return g
def fixed(g):
    return sum(i==x for i,x in enumerate(g))
def inner(x,y):
    return sum(a*b for a,b in zip(x,y))
def moved(g):
    return [3*int(g[j]==i)-1 for i,j in product(range(3),repeat=2)]
def transform(a,M,b):
    # P_a M P_b^T
    return [M[3*inv[a][i]+inv[b][j]] for i,j in product(range(3),repeat=2)]
def product_sum(W,M):
    total=[0]*9
    for a,b,p in W:
        for j,t in enumerate(transform(a,M,b)):
            total[j]+=p*t
    return total
def weights(left,right):
    # Two y-vertices at each plane and two distinct transverse y-links.
    # Each axial layer has two Wilson factors. For the two-dimensional
    # summand of S3 and beta=2 log 2 a weight is proportional to 2^fix.
    return [(a,b,2**(fixed(word(a,right[1],inv[b],inv[left[1]]))+
                     fixed(word(b,right[0],inv[a],inv[left[0]]))))
            for a,b in product(G,repeat=2)]
def determinant(M):
    if not M:
        return 1
    return sum((-1)**j*M[0][j]*determinant([r[:j]+r[j+1:] for r in M[1:]])
               for j in range(len(M)))

def layer_test():
    B=[[((i==a)-(i==2))*((j==b)-(j==2))
        for i,j in product(range(3),repeat=2)] for a,b in product(range(2),repeat=2)]
    fixed_vector=[1]*9
    count=0
    for k in range(6):
        left=(G[k],G[(k+1)%6])
        right=(G[(2*k)%6],G[(k+4)%6])
        W=weights(left,right)
        mass=sum(p for _,_,p in W)
        mapped=[product_sum(W,b) for b in B]
        A=[[mass**2*inner(x,y)-inner(u,v) for y,v in zip(B,mapped)]
           for x,u in zip(B,mapped)]
        for i in range(1,5):
            assert determinant([row[:i] for row in A[:i]])>0
        assert product_sum(W,fixed_vector)==[mass]*9
        count+=1
    print("strict contractions on moving matrices",count,"fixed control passed")


def loop_test():
    links=[(G[1],G[3]),(G[4],G[0]),(G[2],G[1]),(G[5],G[2])]
    count=0
    for length in (1,2,3):
        for full_turn in (False,True):
            Y=links[:length]+[links[0] if full_turn else links[length]]
            W=[weights(Y[j],Y[j+1]) for j in range(length)]
            end=moved(Y[-1][1])
            for A in reversed(W):
                end=product_sum(A,end)
            matrix=inner(moved(Y[0][1]),end)
            direct=0
            for steps in product(*W):
                a=word(*(x for x,_,_ in steps))
                b=word(*(x for _,x,_ in steps))
                h=word(a,Y[-1][1],inv[b],inv[Y[0][1]])
                direct+=(fixed(h)-1)*prod(w for _,_,w in steps)
            assert matrix==9*direct
            count+=1
    print("actual matrix product comparisons including seam",count)


def times(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def add(A,B,c=1):
    return [[x+c*y for x,y in zip(row,col)] for row,col in zip(A,B)]
def skew(x,y,z):
    return [[0,-z,y],[z,0,-x],[-y,x,0]]
def derivatives():
    count=noncommuting=0
    for x in product((-1,0,1),repeat=6):
        A,B=skew(*x[:3]),skew(*x[3:])
        derivative=add(add(times(A,A),times(B,B)),times(B,A),-2)
        C=add(A,B,-1)
        comm=add(times(A,B),times(B,A),-1)
        assert derivative==add(times(C,C),comm)
        noncommuting+=int(derivative!=times(C,C))
        count+=1
    print("second derivative",count,"noncommuting terms required",noncommuting)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    layer_test()
    loop_test()
    derivatives()

