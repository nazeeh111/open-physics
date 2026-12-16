"""Exact finite Dirichlet resolvents and their first two mass derivatives."""
from fractions import Fraction as F


# Local copy for isolated execution. The original helpers are in cubic_action_check.py.
def tr(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mm(A,B):
    return [[dot(a,b) for b in tr(B)] for a in A]


def solve(A,b):
    M=[list(a)+[c] for a,c in zip(A,b)]
    n=len(M)
    for i in range(n):
        p=M[i][i]
        M[i]=[v/p for v in M[i]]
        for j in range(n):
            if j!=i:
                M[j]=[a-M[j][i]*x for a,x in zip(M[j],M[i])]
    return [a[-1] for a in M]


def I(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]
def scaled(x,s):
    return [[s*v for v in row] for row in x]
def plus(x,y):
    return [[a+b for a,b in zip(u,v)] for u,v in zip(x,y)]
def direct(M):
    return [list(row) for row in tr([solve(M,b) for b in I(len(M))])]
def calc(n,r):
    z=r+1/r-2
    d=[[F((t+1==j)-(t==j)) for j in range(1,n)] for t in range(n)]
    g=direct(plus(mm(tr(d),d),scaled(I(n-1),z)))
    def s(k): return r**(-k)-r**k
    assert g==[[s(min(i,j))*s(n-max(i,j))/(s(1)*s(n))
                for j in range(1,n)] for i in range(1,n)]
    p=direct(plus(mm(d,tr(d)),scaled(I(n),z)))
    def double(x): return mm(mm(d,x),tr(d))
    assert double(g)==plus(I(n),scaled(p,-z))
    p2=mm(p,p)
    g2=mm(g,g)
    assert double(g2)==plus(p,scaled(p2,-z))
    assert double(mm(g,g2))==plus(p2,scaled(mm(p,p2),-z))
    assert all(sum(row)==1/z and min(row)>=0 for row in p)
    return double(g2)!=p
if __name__=='__main__':
    rows=[calc(n,r) for n in range(2,9) for r in (F(1,2),F(9,10),F(30,31),F(3,4))]
    print('rational hyperbolic kernels, differentiated identities and missing derivative failures',
          len(rows),2*len(rows),sum(rows))
