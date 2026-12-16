"""Exact verification of the boundary divergence identity in four dimensions."""
from collections import Counter
from itertools import combinations, product

def shift(x, i, dx=1):
    y = list(x)
    y[i] += dx
    return tuple(y)

def verify(N):
    axes = range(4)
    V = list(product(range(N+1), repeat=4))
    E = [(x,i) for x in V for i in axes if x[i]<N]
    F = [(x,i) for x,i in E if all(0<x[j]<N for j in axes if j!=i)]
    curl = {e: Counter() for e in F}
    for x in V:
        for i,j in combinations(axes,2):
            if x[i]>=N or x[j]>=N:
                continue
            face = {(x,i):1, (shift(x,i),j):1, (shift(x,j),i):-1, (x,j):-1}
            for e, v in face.items():
                if e in curl:
                    curl[e].update({f:w*v for f,w in face.items()})
    for e in F:
        x,i=e
        lhs = curl[e]
        rhs = Counter()
        for endpoint, sign in ((x,-1),(shift(x,i),1)):
            for j in axes:
                if endpoint[j]>0:
                    lhs[shift(endpoint,j,-1),j] += sign
                if endpoint[j]<N:
                    lhs[endpoint,j] -= sign
            if endpoint[i] in (0,N):
                # Subtract normal component of the boundary divergence.
                # The remaining tangential component is zero in boundary gauge.
                lhs[e] -= 1
        for j in axes:
            for k in (-1,1):
                if j==i and x[i]+k not in range(N):
                    continue
                rhs[e]+=1
                rhs[shift(x,j,k),i]-=1
        assert lhs==rhs,(N,e,lhs,rhs)
    return len(F)

print('mixed Hodge rows verified',sum(verify(N) for N in (2,3,4,5)))
