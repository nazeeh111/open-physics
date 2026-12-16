"""Independent checks of the matrix product rule and the weak-tail refinement."""
from itertools import combinations, permutations
from random import Random

gen=Random(12444325)


def mat():
    return tuple(tuple(gen.randrange(-3,4) for _ in range(3)) for _ in range(3))


def transpose(A):
    return tuple(zip(*A))


def mul(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(a,b)) for b in transpose(B)) for a in A)


def add(A,B,sign=1):
    return tuple(tuple(x+sign*y for x,y in zip(a,b)) for a,b in zip(A,B))


def sub(A,B):
    return add(A,B,-1)


def skew():
    x=mat()
    return sub(x,transpose(x))


def trace(A):
    return sum(A[i][i] for i in range(3))


def main():
    counts=dict(curvature=0, wrong_sign=0, cyclic=0, tails=0)
    for _ in range(32):
        T=mat()
        A=[skew() for _ in range(4)]
        d=[mat() for _ in range(4)]
        D=[add(y,mul(x,T)) for x,y in zip(A,d)]
        for i,j in combinations(range(4),2):
            dA=skew()
            F=add(dA,sub(mul(A[i],A[j]),mul(A[j],A[i])))
            dL=add(sub(mul(A[j],d[i]),mul(A[i],d[j])),mul(dA,T))
            left=add(sub(mul(transpose(d[i]),D[j]),mul(transpose(d[j]),D[i])),
                     mul(transpose(T),dL))
            first=sub(mul(transpose(D[i]),D[j]),mul(transpose(D[j]),D[i]))
            second=mul(transpose(T),mul(F,T))
            assert left==add(first,second)
            counts["curvature"]+=1
            counts["wrong_sign"]+=left!=sub(second,first)
        a=[mul(transpose(T),L) for L in D]
        z=0
        for i,j,k,l in permutations(range(4)):
            seq=i,j,k,l
            inv=sum(seq[b]>seq[c] for b,c in combinations(range(4),2))
            z+=(-1)**inv*trace(mul(mul(a[i],a[j]),mul(a[k],a[l])))
        assert z==0
        counts["cyclic"]+=1
    for p in (2,4):
        for _ in range(25):
            x=sorted((gen.randrange(1,200) for _ in range(80)),reverse=True)
            M=0
            total=0
            for n,y in enumerate(x,1):
                M=max(M,n*y**p)
                total+=y
                assert ((p-1)*total)**p<=p**p*M*n**(p-1)
                counts["tails"]+=1
    print(counts)


if __name__=="__main__":
    main()
