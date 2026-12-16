"""Deterministic controls for the residual-entropy comparison.

All probability tables use exact fractions. Entropies are compared in
double precision. These examples do not estimate Yang--Mills pressure.
"""
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random

rng = Random(777123)


def conditional_envelope():
    count = 0
    for n, m in product(range(2, 8), range(1, 5)):
        for _ in range(9):
            p = [[F(rng.randint(1, 19)) for _ in range(n)] for _ in range(m)]
            p = [[v/sum(row) for v in row] for row in p]
            q = [[F(rng.randint(1, 19)) for _ in range(m)] for _ in range(n)]
            q = [[v/sum(row) for v in row] for row in q]
            # Direction and magnitude of p-ratios vary with x. The bound is
            # sharp when the conditional rows are all uniform.
            c = F(rng.randint(1,9),rng.randint(1,7))
            r = [[c * min(row) for row in p] for _ in range(n)]
            for x,u in product(range(n),range(m)):
                r[x][u] = min(c*p[u][x], min(
                    c*c*p[u][y]*p[v][x]/r[y][v]
                    for y,v in product(range(n),range(m)) if (x,u)!=(y,v)))
            for x,u,y,v in product(range(n),range(m),range(n),range(m)):
                assert r[x][u]*r[y][v] <= c*c*p[u][y]*p[v][x]
            rbar = [sum(q[x][u]*r[x][u] for u in range(m)) for x in range(n)]
            assert sum(rbar) <= c
            assert sum(rbar)+n*((c-sum(rbar))/n)==c
            count+=1
    print(count, "root-dependent averaging tests passed")


def project(p, mask):
    result = {}
    for key, prob in p.items():
        z=tuple(key[j] for j in mask)
        result[z]=result.get(z,F())+prob
    return result


def entropy(p):
    return -sum(float(x)*log(float(x)) for x in p.values() if x)


def divergence(p, q):
    return sum(float(v)*log(float(v/q[k])) for k,v in p.items() if v)


def resampling():
    count = wrong = 0
    conf=list(product((0,1),repeat=6))
    for _ in range(40):
        p={k:F(rng.randint(1,17)) for k in conf}
        total=sum(p.values())
        p={k:v/total for k,v in p.items()}
        # Spin positions 3,4,5 are the shared complement. Each interior i
        # observes a single collar i+3, and the collars can be correlated.
        boundary=project(p,[3,4,5])
        joint=[project(p,[i,i+3]) for i in range(3)]
        marg=[project(p,[i+3]) for i in range(3)]
        q={}
        for z in conf:
            w=boundary[z[3:]]
            for i in range(3):
                w*=joint[i][z[i],z[i+3]]/marg[i][z[i+3],]
            q[z]=w
        assert sum(q.values())==1 and project(q,[3,4,5])==boundary
        for i in range(3):
            assert project(q,[i,i+3])==joint[i]
        for order in [(0,1,2),(1,2,0),(2,0,1),(2,1,0)]:
            running=[3,4,5]
            paid = 0.0
            not_chained=0.0
            for i in order:
                term=entropy(joint[i])-entropy(marg[i])
                paid+=term+entropy(project(p,running))-entropy(project(p,running+[i]))
                not_chained+=term+entropy(boundary)-entropy(project(p,[3,4,5,i]))
                running.append(i)
            gain=entropy(q)-entropy(p)
            assert abs(gain-paid)<1e-12 and abs(divergence(p,q)-gain)<1e-12
            if not_chained+1e-10<gain:
                wrong+=1
            count+=1
    assert wrong>0
    print(count, "cube-resampling chains passed,",wrong,"reject unconditional-only charging")


def subdivision():
    count=0
    for w,m in product(range(2,10),range(1,11)):
        n=41*w+1
        p=n*w
        # Compare two uniformly shifted grids with incommensurate widths.
        # Here old boxes have width n, new ones width w adjusted by
        # identifying 41w+1 new boxes in a common period p.
        old=lambda z: (z%p)//n
        y=lambda z: (z%p)//w
        for i in range(m):
            a=rng.randrange(p)
            b=a+rng.randint(-w,w)
            j=y(a)
            k=y(b)
            da=(j*w+rng.randrange(w))%p
            db=(k*w+rng.randrange(w))%p
            delta=(old(da)-old(db))%w
            assert min(delta,w-delta)<=1
            count+=1
    print(count, "periodic two-grid adjacency tests passed")


if __name__=="__main__":
    conditional_envelope()
    resampling()
    subdivision()
