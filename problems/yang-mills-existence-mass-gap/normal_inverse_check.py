"""Rational time-block tests for the massless normal inverse."""
from fractions import Fraction as Q
from random import Random


# Local copy for isolated execution. The original helpers are in cubic_action_check.py.
def tr(A):
    return list(zip(*A))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mv(A,x):
    return [dot(a,x) for a in A]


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



def longitudinal(n,s):
    c=Q(1,32)
    r=1-c*s*s
    rows=[]
    for j in range(n):
        rows.append([Q((i==j+1)-(i==j)) for i in range(1,n)]+[s*(i==j) for i in range(n)])
    for j in range(n):
        rows.append([-c*s*(i==j) for i in range(1,n)]+[Q(i==j) for i in range(n)])
    normal=[r**(n-1-j) for j in range(n)]
    normal += [-s*x for x in normal]
    assert not any(mv(tr(rows),normal))
    inputs=[Q((i+3)**2-7*i,11) for i in range(2*n)]
    coef=dot(inputs,normal)/dot(normal,normal)
    p=[x-coef*y for x,y in zip(inputs,normal)]
    y=[Q(0)]
    for j in range(n):
        y.append(r*y[-1]+p[j]-s*p[j+n])
    assert y[-1]==0
    v=[p[j+n]+c*s*y[j] for j in range(n)]
    ans=y[1:-1]+v
    assert ans==solve(mm(tr(rows),rows),mv(tr(rows),inputs))
    assert mv(rows,ans)==p
    return coef!=0


def transverse(n,s):
    dc=[[Q((i==j+1)-(i==j)) for i in range(1,n)] for j in range(n)]
    N=mm(tr(dc),dc)
    G=mm(dc,tr(dc))
    assert all(sum(row)==0 for row in G)
    for i in range(n-1):
        N[i][i]+=s*s
    for i in range(n):
        G[i][i]+=s*s
    h=[Q(i**2+4*i+1,9) for i in range(n)]
    lhs=mv(dc,solve(N,mv(tr(dc),h)))
    if s:
        rhs=solve(G,h)
        assert lhs==[a-s*s*b for a,b in zip(h,rhs)]
    else:
        assert lhs==[a-sum(h)/n for a in h]
    return sum(lhs)==0


if __name__=="__main__":
    checks=[(n,Q(1,z)) for n in range(2,11) for z in (1,2,3,7,13)]
    checks += [(n,Q(0)) for n in range(2,11)]
    print("longitudinal projections and omitted-normal failures:",len(checks),
          sum(longitudinal(n,s) for n,s in checks))
    print("transverse Dirichlet–Neumann and zero-mode identities:",
          sum(transverse(n,s) for n,s in checks))
