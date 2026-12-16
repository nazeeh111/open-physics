"""Exact stencil and heat-norm controls for surface-static."""
from fractions import Fraction as Q
from random import Random
rng=Random(17647)

def diff(F,t,x,a,b):
    return F(t+a,x+b)+F(t-a,x-b)-2*F(t,x)

stencils = wrong = 0
for p in (5,7,8,12,17):
    table=[[rng.randint(-140,140) for _ in range(p)] for _ in range(p)]
    def F(t,x):
        return table[t%p][x%p]
    for x in range(p):
        for h in range(p):
            left=2*diff(F,0,x,h,0)
            right=diff(F,0,x,h,h)+diff(F,0,x,h,-h)
            correction=diff(F,h,x,0,h)+diff(F,-h,x,0,h)
            assert left==right-correction
            wrong += left!=right
            stencils+=1

heat=wrong_heat=0
for u in range(1,9):
    for v in range(1,9):
        for n in range(2,7):
            A=[[Q(rng.randint(-12,12),13) for _ in range(n)] for _ in range(n)]
            B=[[Q(rng.randint(-12,12),13) for _ in range(n)] for _ in range(n)]
            def pair(X,Y):
                return sum(X[i][j]*Y[i][j]*Q(1,2**(2*(u*i+v*j)))
                            for i in range(n) for j in range(n))
            D=[[A[i][j]-B[i][j] for j in range(n)] for i in range(n)]
            square=sum((Q(1,2**(u*i+v*j))*D[i][j])**2
                       for i in range(n) for j in range(n))
            assert square==pair(A,A)-pair(A,B)-pair(B,A)+pair(B,B)
            wrong_heat += pair(list(zip(*D)),D)!=square
            heat += 1

geom = bad = 0
for P in range(72,1200,12):
    for c in (P//3,P//4):
        for sigma in (-1,1):
            p={(t+sigma*x)%P for t in (0,P//2) for x in (0,c)}
            assert len(p)==4
            geom+=1
    p={(t+x)%P for t in (0,P//2) for x in (0,P//2)}
    bad += len(p)<4
print("stencils and missing-correction failures",stencils,wrong)
print("heat squares and missing-adjoint failures",heat,wrong_heat)
print("oblique cuts and half-period failures",geom,bad)
