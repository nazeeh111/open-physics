"""Exact finite strip endpoint law controls, including the correction term."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import defaultdict

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def power(a,n):
    y=a
    for _ in range(n-1):
        y=matmul(y,a)
    return y

def test(K,q,omega,g):
    u=omega+g
    tau=2*u
    A=power(K,omega)
    G=power(K,g)
    H=power(K,tau-omega)
    W=lambda t:sum(v[i] for i,v in enumerate(power(K,t)))
    Wlong=W(q*tau)
    S=list(product(range(2),repeat=2))
    m=[A[x][y]*H[y][x]/W(tau) for x,y in S]
    P=[[G[y][z]*A[z][a]*G[a][x]/H[y][x] for z,a in S] for x,y in S]
    assert sum(m)==1 and all(sum(row)==1 for row in P)
    assert all(m[i]*P[i][j]==m[j]*P[j][i] for i,j in product(range(4),repeat=2))
    B=power(P,q)
    marg=[defaultdict(int) for _ in range(2*q)]
    ns=pu=ms=0
    for v in product(range(4),repeat=2*q):
        pairs=list(zip(v,v[1:]+v[:1]))
        pm=prod(P[i][j] for i,j in pairs)
        p=m[v[q]]*pm/B[v[0]][v[q]]
        ns+=pm
        pu+=p
        base=prod(A[S[i][0]][S[i][1]]*G[S[i][1]][S[j][0]] for i,j in pairs)/Wlong
        ms+=base
        assert p/base==(Wlong*m[v[q]]/B[v[0]][v[q]]*
                         prod(G[S[j][1]][S[i][0]]/H[S[i][1]][S[i][0]] for i,j in pairs))
        if q==1:
            assert p==base
        for a,(i,j) in enumerate(pairs):
            marg[a][i,j]+=p
    assert pu==ms==1 and ns!=1
    assert all(tab[i,j]==m[i]*P[i][j] for tab in marg for i,j in product(range(4),repeat=2))
    assert any(m[i]*P[i][j]!=m[i]*P[i][S.index(S[j][::-1])]
               for i,j in product(range(4),repeat=2))
    return len(marg)*16

count=0
for K in ([[Q(3,4),Q(1,4)],[Q(1,4),Q(3,4)]],
          [[Q(9,10),Q(1,5)],[Q(1,5),Q(3,5)]]):
    for q,omega,g in ((1,2,2),(2,2,3),(2,4,2),(3,2,5)):
        count+=test(K,q,omega,g)
print("strip pair masses",count)
ct=0
for lengths in product((3,5,7,11),repeat=5):
    divisors={1}
    bound=Q(1)
    for u in lengths:
        bound=max(bound,Q(u,max(divisors)))
        divisors|={k*u for k in divisors}
    ordered=sorted(divisors)
    assert all(Q(y,x)<=bound for x,y in zip(ordered,ordered[1:]))
    ct+=1
print("blocking divisor tests",ct)
