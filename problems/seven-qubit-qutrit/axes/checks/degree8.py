"""Local four-qubit matrices for the two unmarked sites."""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations,combinations_with_replacement,permutations,product
from math import gcd,lcm,comb,prod,factorial

def check(test,*why):
    if not test:raise ValueError(why)

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def tr(A):
    return [list(t) for t in zip(*A)]

def mat(A,B):
    T=tr(B)
    return [[sum(x*y for x,y in zip(r,c)) for c in T] for r in A]

def add(*pairs):
    return [[sum(a*A[i][j] for a,A in pairs) for j in range(len(row))]
            for i,row in enumerate(pairs[0][1])]

def inverse(A):
    n=len(A)
    B=[[Fraction(x) for x in u+v] for u,v in zip(A,eye(n))]
    for k in range(n):
        i=next(i for i in range(k,n) if B[i][k])
        B[k],B[i]=B[i],B[k]
        B[k]=[x/B[k][k] for x in B[k]]
        for i in range(n):
            if i!=k and B[i][k]:
                B[i]=[x-B[i][k]*y for x,y in zip(B[i],B[k])]
    return [row[n:] for row in B]

def parity(g):
    return (-1)**sum(a>b for a,b in combinations(g,2))

def swap(i,j):
    t=list(range(4))
    t[i],t[j]=t[j],t[i]
    return tuple(t)

def perm(g,d=2):
    # P_g sends an input word v to (v[g[0]],...,v[g[3]]).
    rows=eye(d**4)
    out=[None]*len(rows)
    for row,w in zip(rows,product(range(d),repeat=4)):
        key=sum(d**(3-i)*w[x] for i,x in enumerate(g))
        out[key]=row
    return out

ID=(0,1,2,3)
GROUP=list(permutations(ID))
LETTERS=[()]+list(combinations(ID,2))+list(combinations(ID,3))+[
    ID,(0,2,1,3),(0,3,1,2)]

def local_basis():
    # B_ij = I - 2 swap_ij. The ordered triple is skew.
    B={():eye(16)}
    for w in LETTERS[1:]:
        i,j=w[:2]
        if len(w)==2:
            B[w]=add((1,B[()]),(-2,perm(swap(i,j))))
        if len(w)==3:
            k=w[2]
            B[w]=add((1,mat(B[i,j],B[i,k])),(1,B[j,k]))
        if len(w)==4:B[w]=mat(B[i,j],B[w[2:]])
    for w,M in B.items():
        check(tr(M)==add(((-1)**len(w),M)),'transpose parity')
    return list(B.values())

def relabel(w,g):
    t=tuple(g[i] for i in w)
    if len(t)==4:
        a,b=sorted((sorted(t[:2]),sorted(t[2:])))
        return tuple(a+b),1
    return tuple(sorted(t)),parity(t) if len(t)==3 else 1

def coeff(B,P):
    # Columns express B_j P in the independent basis B.
    A=[sum(Y,[]) for Y in B]
    D=[sum(mat(Y,P),[]) for Y in B]
    T=mat(inverse(mat(A,tr(A))),mat(A,tr(D)))
    check(mat(tr(T),A)==D,'right permutation')
    return T

def integer(T):
    d=lcm(*(x.denominator for row in T for x in row))
    return [[int(x*d) for x in row] for row in T],d

def weight_vectors():
    # Orthogonal highest weights of dimensions 1,3,2.
    def v(*pairs):
        row=[0]*16
        for i,x in pairs:row[i]=x
        return row
    F=[[v((0,1))],
       [v((1,1),(2,-1)),v((4,1),(8,-1)),v((1,1),(2,1),(4,-1),(8,-1))],
       [v((5,1),(10,1),(6,-1),(9,-1)),
        v((5,1),(10,1),(6,1),(9,1),(3,-2),(12,-2))]]
    return F

def entries(M):
    return [z for f in weight_vectors() for v in mat(f,mat(M,tr(f))) for z in v]

def change(B,p,g):
    T=coeff(B,perm(g))
    # Spin transpose acts by a sign per supported factor.
    J=[[(-1)**sum(i<p for i in w)*x for x in row] for row,w in zip(T,LETTERS)]
    D=mat(tr([entries(M) for M in B]),J)
    U,d=integer(D)
    check(d==1,'integral local matrix')
    return U
