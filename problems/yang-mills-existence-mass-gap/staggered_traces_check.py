"""Exact checks of the positive weight, similarity and power-sum estimates.

All tensor entries below are Gaussian integers. The eigenvalue bound is
checked via its stronger Hilbert--Schmidt precursor after diagonal
similarity. No numerical diagonalization or external dependencies.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random


def add(A,i,j,z):
    if z!=(0,0):
        u,v=A.get((i,j),(0,0))
        A[i,j]=u+z[0],v+z[1]


def square_mod(z):
    return z[0]*z[0]+z[1]*z[1]


def prod(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c


def mm(A,B):
    L={}
    for (i,j),z in A.items():
        for (k,l),w in B.items():
            if j==k:
                add(L,i,l,prod(z,w))
    return L


def traces():
    # Each edge i→j is sent to a distinct pair of physical labels (a,b).
    # Its coefficient has modulus root[i]*root[j]. This gives
    # E=vec(H) vec(H)* with H_ii=root[i]^2 by exact pair orthogonality.
    rng=Random(85361)
    all_tests = sharp = raw_fail = wrong_fail = 0
    for d,roots in [(2,(1,1)),(2,(1,2)),(2,(2,3)),(3,(1,2,3))]:
        for bsize in (1,d,d*d):
            if d==2:
                orders=permutations(range(4))
            else:
                orders=(rng.sample(range(9),9) for _ in range(16))
            for p in orders:
                phase=[rng.choice([(1,0),(-1,0),(0,1),(0,-1)]) for _ in p]
                indices=list(product(range(d),repeat=2))
                h=[r*r for r in roots]
                T=sum(r*r for r in h)
                K={}
                for i,(x,y) in enumerate(indices):
                    a,b=divmod(p[i],bsize)
                    K[x,y]=(a,b,tuple(t*roots[x]*roots[y] for t in phase[i]))
                R={}
                for x,u,y,v in product(range(d),repeat=4):
                    a,b,z=K[x,u]
                    c,e,w=K[y,v]
                    val=prod((z[0],-z[1]),w)
                    assert (val if (a,b)==(c,e) else (0,0)) == (
                        (h[x]*h[u],0) if x==y and u==v else (0,0))
                    if b==e:
                        add(R,(x,y,a),(u,v,c),val)
                R3=mm(mm(R,R),R)
                raw=0
                wt=Q(0)
                wrong=Q(0)
                for ((x,y,_),(u,v,_)),z in R3.items():
                    q=Q(h[x]*h[v],h[y]*h[u])
                    a=square_mod(z)
                    raw+=a
                    wt+=a*q
                    wrong+=a/q
                assert wt<=T**6
                R6=mm(R3,R3)
                tr=sum(z[0] for (x,y),z in R6.items() if x==y)
                assert 0<=tr<=wt
                if bsize in (1,d*d):
                    # With one transverse alphabet trivial the shift has
                    # no effect on the cyclic trace.
                    assert tr==wt==T**6
                all_tests+=1
                sharp+=wt==T**6
                raw_fail+=raw>T**6
                wrong_fail+=wrong>T**6
    assert raw_fail and wrong_fail and sharp
    return all_tests,sharp,raw_fail,wrong_fail


def arithmetic():
    # Exact pressure coefficients, reverse basis and occupation-count bounds.
    budgets = grids = slopes = 0
    for n in range(7,71):
        for J in (Q(1),Q(1,2)):
            for m in (4,8,20,28):
                for q in (4,12,32):
                    area=J*q*m
                    assert 12*(area/2)/(n*area)==Q(6,n)
                    assert Q(n-6,n)+Q(6,n)==1
                    budgets+=1
    for den in range(1,21):
        for j in range(-den+1,den):
            if not j: continue
            y=Q(j,4*den)
            for m in (8,21,56):
                t=m*(1+y/2)
                x=m*y/2
                s=9*m
                L=s*(t+x)/t
                k=(s/t).denominator*(L/abs(x)).denominator
                assert (k*s/t).denominator==(k*L/abs(x)).denominator==1
                assert k*L*t==k*s*(t+x)
                assert k*L/(t+x)==k*s/t
                grids+=1
            g=Q(1,13)
            linear=1+y/2-g*abs(y)/2
            curved=2*(1+y)/(2+y)*(1-g*abs(y)/(2+y))
            assert linear-curved == y*y*(2+y-g*abs(y))/(2*(2+y)**2) >=0
            slopes+=1
    return budgets,grids,slopes


def hermitian():
    # Orthogonal Hermitian eigenvectors of an E commuting with the adjoint.
    # Pauli matrices satisfy |M|=I. This also checks the sign of bar M on
    # the purely imaginary skew-transpose matrix.
    unit=[[(1,0),(0,0)],[(0,0),(1,0)]]
    pauli=[unit,[[(0,0),(1,0)],[(1,0),(0,0)]],
        [[(0,0),(0,-1)],[(0,1),(0,0)]],[[(1,0),(0,0)],[(0,0),(-1,0)]]]
    tests=bad=0
    for U in pauli:
        M={(i,j):U[i][j] for i,j in product(range(2),repeat=2)}
        G={}
        for x,y,u,v in product(range(2),repeat=4):
            a,b=M[y,v]
            p=prod(M[x,u],(a,-b))
            assert p==prod(M[x,u],M[v,y])
            bad+=p!=prod(M[x,u],M[y,v])
            add(G,(x,y),(u,v),p)
            tests+=1
        GG=mm(G,G)
        for i,j in product(list(product(range(2),repeat=2)),repeat=2):
            assert GG.get((i,j),(0,0))==((1,0) if i==j else (0,0))
    assert bad
    return tests,bad


if __name__=="__main__":
    print("matrix tests, equality, raw failures, inverse failures",*traces())
    print("cover normalizations, grid swaps, slope identities",*arithmetic())
    print("Hermitian signs, missing conjugations caught",*hermitian())
