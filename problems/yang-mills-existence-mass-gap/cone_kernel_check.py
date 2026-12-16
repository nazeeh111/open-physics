"""Exact controls for dominated plane kernels and diagonal errors."""
from fractions import Fraction as Q

def determinant(M):
    if not M: return Q(1)
    return sum(((-1)**i)*a*determinant([r[:i]+r[i+1:] for r in M[1:]])
               for i,a in enumerate(M[0]))

def gram(v,d):
    return [[sum(a*b*w for a,b,w in zip(x,y,d)) for y in v] for x in v]

n=0
for k in range(2,8):
    q=Q(1,k)
    for phase in (-1,1):
        v = [[q**t, phase**x * (q/2)**t, (-1)**x*(q/3)**t]
             for t,x in ((1,0),(1,1),(2,0))]
        assert determinant(v) != 0
        for d in ([Q(1,2),0,1],[1,Q(2,3),Q(1,5)]):
            for weights in (d,[1-s for s in d]):
                M=gram(v,weights)
                assert all(determinant([r[:j] for r in M[:j]])>=0 for j in range(1,4))
            assert determinant(gram(v,[1,1,-1]))<0
            n+=1
for N in range(1,80):
    assert Q(sum(i==j for i in range(N) for j in range(N)),N*N)==Q(1,N)
for b in range(2,9):
    L=[Q(2)**((i//b)**3) for i in range(25)]
    K=[min(Q(3,2)**(i-j)*L[j] for j in range(i+1)) for i in range(len(L))]
    assert all(K[i-1]<=K[i]<=Q(3,2)*K[i-1] for i in range(1,len(K)))
    assert sum(1/x for x in K)<=3*sum(1/x for x in L)
print(n,"dominated kernels and violating controls, 79 diagonal identities, 7 jumping sequences")
