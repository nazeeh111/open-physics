"""Check the finite control in residual-entropy.tex using direct slice equality matrices."""
from itertools import product, combinations
from fractions import Fraction as F
from math import prod, comb
def candidates(d, q, n, j, b):
    sl=[i for i in range(d) if i != j]
    for i in range(d):
        labels=list(combinations([h for h in range(d) if h != i],q))
        frozen=sum(prod(n[h] for h in sl if h not in C) for C in labels if j in C)
        free=sum(prod(n[h] for h in sl if h not in C) for C in labels if j not in C)
        yield (b**free,b**frozen)
def counts():
    examples, laws, rejects, tests=0,0,0,0
    for d in range(2,7):
        for q in range(1,d):
            A=comb(d-2,q-1)
            for n in [[2]*d,[4]*d,[2+(i%3)*2 for i in range(d)]]:
                for b in [2,3]:
                    direct=sum(b**sum(prod(n[h] for h in range(d) if h not in B) for B in combinations([h for h in range(d) if h!=i],q)) for i in range(d))
                    for j in range(d):
                        pairs=list(candidates(d,q,n,j,b))
                        assert pairs[j][1]==1
                        assert all(x*b**A<=pairs[j][0] for i,(x,y) in enumerate(pairs) if i!=j)
                        assert sum(x**n[j]*y for x,y in pairs)==direct
                        examples+=1
                        if len(set(n))==1:
                            m=n[j]
                            for t in [m//2,m,2*m]:
                                w=sum(F(x,pairs[j][0])**t*y for x,y in pairs)
                                assert w==1+(d-1)*F(b)**(A*m**(d-1-q)*(m-t))
                                tests+=1
                                if q==d-1 and d>=3 and t==m//2:
                                    assert w>=b**(m-t)
                                    rejects+=1
                        # A diagonal reflection interchanges orientations.
                        if len(set(n))==1:
                            signs=[int(i==j)-int(i==(j+1)%d) for i in range(d)]
                            assert sum(a*(-a) for a in signs)==-2
                            laws+=1
    print("direct rectangles, cubes, reflected pairs, zero-density rejections",examples,tests,laws,rejects)
def nesting():
    cases=0
    for M in range(2,17):
        lam=[M+2]+[(M-k)//2+1 for k in range(1,M)]+[0]
        def entry(i,j):
            return sum((lam[k-1]-lam[k])*(
                F(int(i==j)) if min(i,j)<k-1 else F(1,M-k+1))
                       for k in range(1,M+1))
        mat=[[entry(i,j) for j in range(M)] for i in range(M)]
        assert min(min(r) for r in mat)>=F(lam[0]-lam[1],M)>0
        for k in range(M):
            v=[1]*M if k==0 else [0]*(k-1)+[M-k]+[-1]*(M-k)
            assert [sum(r[j]*v[j] for j in range(M)) for r in mat]==[lam[k]*x for x in v]
            cases+=1
    print("strictly positive matrix controls",cases)
counts()
nesting()
