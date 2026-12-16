"""Exact finite controls for a mass-regularized normal correction."""
from fractions import Fraction as Q
from random import Random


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


def controls():
    count=mass=end=0
    rng=Random(91)
    for n in range(2,13):
        mu=Q(1,n)
        for rep in range(7):
            A=[[Q(rng.randrange(-3,4)) for _ in range(n+2)] for _ in range(n+1)]
            D=A[:n-1]
            A0=[row[1:-1] for row in A]
            D0=A0[:n-1]
            N=mm(tr(A0),A0)
            for i in range(n):
                N[i][i]+=mu
            u=[Q(rng.randrange(-7,7),5) for _ in range(n+2)]
            boundary=[u[0]]+[0]*n+[u[-1]]
            F=[Q(rng.randrange(-9,9),4) for _ in D]
            q=solve(N,mv(tr(D0),F))
            lhs=dot(mv(A,u),mv(A0,q))
            m=-mu*dot(u[1:-1],q)
            e=dot(mv(A,boundary),mv(A0,q))-dot(mv(D,boundary),F)
            assert lhs==dot(mv(D,u),F)+m+e
            assert dot(mv(A0,q),mv(A0,q))<=dot(F,F)
            assert mu*dot(q,q)<=dot(F,F)
            mass+=m!=0
            end+=e!=0
            count+=1
    return count,mass,end


def tracefree():
    rng=Random(71)
    checks=0
    for _ in range(120):
        # The derivative of each bracket slot in quaternion coordinates
        # is a skew matrix; space and replica coefficients are scalar.
        A=[[0]*3 for _ in range(3)]
        for _ in range(15):
            x,y,z=[rng.randrange(-4,5) for _ in range(3)]
            k=Q(rng.randrange(-8,9),8)
            for i,row in enumerate(((0,-z,y),(z,0,-x),(-y,x,0))):
                for j,v in enumerate(row):
                    A[i][j]+=k*v
        assert sum(A[i][i] for i in range(3)) == 0
        assert all(A[i][j]+A[j][i]==0 for i in range(3) for j in range(3))
        checks+=1
    return checks


if __name__=="__main__":
    print("exact pairings, essential mass terms, essential endpoint terms:",*controls())
    print("trace-free bracket derivatives:",tracefree())
