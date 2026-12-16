"""Exact finite controls for the fast-slice Wilson pressure estimate."""
from fractions import Fraction as F
from random import Random

rng=Random(412137)


def dot(u,v):
    return sum(x*y for x,y in zip(u,v))


def tr(A):
    return list(zip(*A))


def mv(A,x):
    return [dot(row,x) for row in A]


def prod(A,B):
    return [mv(tr(B),row) for row in A]


def solve(A,b):
    n=len(A)
    C=[list(map(F,row))+[F(y)] for row,y in zip(A,b)]
    d=F(1)
    for i in range(n):
        p=C[i][i]
        assert p>0
        d*=p
        C[i]=[x/p for x in C[i]]
        for j in range(n):
            if j!=i:
                a=C[j][i]
                C[j]=[y-a*x for x,y in zip(C[i],C[j])]
    return [row[-1] for row in C],d


def compare():
    n=6
    count=negative=0
    for _ in range(40):
        B0=[[rng.randint(-3,3) for _ in range(n)] for _ in range(n)]
        B=prod(B0,tr(B0))
        for j in range(n):
            B[j][j]+=1
        J=[[int(i==j) if i<3 else rng.randint(-3,3) for j in range(3)] for i in range(n)]
        C=prod(tr(J),prod(B,J))
        P=prod(tr(J),J)
        for i in range(n):
            e=[int(i==k) for k in range(n)]
            inv=solve(B,e)[0]
            z=mv(J,solve(C,mv(tr(J),e))[0])
            f=[x-y for x,y in zip(inv,z)]
            assert inv[i]-z[i]==dot(f,mv(B,f))>=0
            # An ambient sandwich by P_W B^{-1} P_W is a larger quantity
            # and its diagonal need not be controlled by diag(B^{-1}).
            q=mv(J,solve(P,mv(tr(J),e))[0])
            negative+=dot(q,solve(B,q)[0])>inv[i]
            count+=1
    assert negative
    print("compressed resolvent identities", count,"invalid projection shortcuts",negative)


def cyclic():
    rows=0
    for w in (F(9,8),F(3,2),F(2),F(7,3)):
        s=w+1/w-2
        for ell in range(1,15):
            a=[[s*int(i==j) for i in range(ell)] for j in range(ell)]
            for i in range(ell):
                j=(i+1)%ell
                a[i][i]+=1
                a[j][j]+=1
                a[i][j]-=1
                a[j][i]-=1
            inverse,det=solve(a,[1]+[0]*(ell-1))
            assert det==w**ell+w**(-ell)-2
            assert inverse[0]==(w**ell+1)/(w**ell-1)/(w-1/w)
            rows+=1
    print("cyclic determinants and diagonal inverses",rows)


if __name__=="__main__":
    compare()
    cyclic()
