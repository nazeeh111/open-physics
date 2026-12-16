"""Independent checks of the Wilson cube and pressure reduction."""
from collections import Counter
from itertools import product, combinations
from math import log, exp, sqrt


def faces(b,m):
    # Every direction uses site cuts. Variables on plaquettes are identified
    # by a canonical lower site and an unordered pair of axes.
    side = 2*b*m
    d = range(4)
    counts = Counter()
    for n in product(range(2*m),repeat=4):
        for i,j in combinations(d,2):
            for u in product(*(range(b+int(r not in (i,j))) for r in d)):
                x = tuple((b*n[r]+(b-u[r]-int(r in (i,j)) if n[r]%2 else u[r]))%side
                          for r in d)
                counts[x,i,j] += 1
    assert len(counts) == 6*side**4
    for (x,i,j),n in counts.items():
        assert n == 2**sum(x[r]%b==0 for r in d if r not in (i,j))
    assert sum(counts.values())>sum(1 for _ in counts)
    return len(counts)


def mult(k,n):
    a,b=2,k
    for _ in range(n):
        a,b=b,k*b-a
    return a


def prod(a):
    out=1
    for x in a:
        out*=x
    return out


def exact(s,k):
    # The trace of multiplication by z on its quadratic field is k.
    # Work in the exact ring Z[ζ]/(ζ²-kζ+1) with ζ=(k+sqrt(k²-4))/2.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c-b*d, a*d+b*c+k*b*d
    def powz(n):
        x=(0,1) if n>=0 else (k,-1)
        n=abs(n)
        y=(1,0)
        while n:
            if n&1:
                y=mul(y,x)
            x=mul(x,x)
            n>>=1
        return y
    total=0
    for lengths in ((2,3,s,s+1),(s,)*4,(s+2,2,s-1,s),(2*s,)*4):
        left=[powz(-prod(v-e*s for v,e in zip(lengths,eps)))
              for eps in product((-1,1),repeat=4)]
        raw=tuple(sum(z) for z in zip(*left))
        for i,t in enumerate(lengths):
            transverse=lengths[:i]+lengths[i+1:]
            right=[]
            for eps in product((-1,1),repeat=3):
                P=prod(v-e*s for v,e in zip(transverse,eps))
                multiplicity=mult(k,s*abs(P))
                assert isinstance(multiplicity,int) and multiplicity>0
                right.append(tuple(y*multiplicity for y in powz(-t*P)))
            assert raw==tuple(sum(z) for z in zip(*right))
            total+=1
    return total


def sharp(s,m,r):
    # At and above s the maximal exponent is always -(ℓ-s)^4.
    # For a large k use the log-sum-exp formula to test the secant factor.
    k=10**42
    logz=log((k+sqrt(k*k-4))/2)
    def p(l):
        e=[-prod(l-i*s for i in eps) for eps in product((-1,1),repeat=4)]
        M=max(e)
        assert M==-(l-s)**4
        return (M*logz+log(sum(exp((t-M)*logz) for t in e)))/l**4
    upper=(r*(m-1)/(m*(r-1)))**4
    ratio=(p(s)-p(m*s))/(p(s)-p(r*s))
    assert 0.996*upper<=ratio<=upper*(1+1e-10)
    return ratio


if __name__=="__main__":
    print(sum(faces(b,m) for b,m in ((2,1),(2,2),(3,1))),
          "periodic plaquette multiplicities passed")
    print(sum(exact(s,k) for s in (2,4) for k in (3,5)),
          "exact positive transfer decompositions passed")
    tests=[sharp(8,m,r) for m in (3,7,21,101,10**6) for r in (2,3)]
    assert max(tests)>15.99
    print("10 secant checks passed, largest ratio",round(max(tests),6))
