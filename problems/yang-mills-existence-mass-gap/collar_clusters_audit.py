"""Independent read-vs-incidence and graph cancellation controls."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import log
from random import Random


def remote_reads():
    # The central forced term is present at index 1. If 0 and 2
    # are repaired, a and c enter through their corrected links.
    eps=Q(-1,29)
    t=Q(1,10**60)
    vals=([1,2],[3,4])
    for a,c in product(*vals):
        def term(mask):
            i,j,k=mask
            return t*j*(1+eps*(1-i)*(1-k)*a*c)
        incidence={(i,j,k):sum((-1)**(i+j+k-u-v-w)*term((u,v,w))
             for u,v,w in product(range(i+1),range(j+1),range(k+1)))
             for i,j,k in product((0,1),repeat=3)}
        assert incidence[0,1,0]==t*(1+eps*a*c)>0
        assert sum(incidence.values())==t
        assert sum(abs(x) for x in incidence.values())<3**3*t
    def g(a,c):
        return t*(1+eps*a*c)
    for a,b,c,d in product(*[range(1,5)]*4):
        # The singleton is its own joined cumulant.
        delta=g(a,c)*g(b,d)-g(a,d)*g(b,c)
        assert delta==t*t*eps*(a-b)*(c-d)
        assert bool(delta)==(a!=b and c!=d)
    print("Two possible remote reads matter even for a singleton incidence.")


def edge_test(n,edges):
    def connected(chosen):
        reached={0}
        while True:
            new=reached.union(*(set(e) for e in chosen if set(e)&reached))
            if new==reached:
                return len(reached)==n
            reached=new
    a=b=0
    for m in range(n-1,len(edges)+1):
        for chosen in combinations(edges,m):
            if connected(chosen):
                a+=(-1)**m
                b+=int(m==n-1)
    assert abs(a)<=b
    if any(i==j for i,j in edges):
        assert a==0


def optional():
    rng=Random(241214)
    for n in range(1,6):
        for _ in range(14):
            edges=[(i,i+1) for i in range(n-1)]
            edges.extend((rng.randrange(n),rng.randrange(n)) for _ in range(4))
            edge_test(n,edges)
    print("70 multigraph alternating sums, including loops and parallel edges, pass.")


def dyadic():
    # For dyadic s, test the explicit threshold geometry with fresh counts.
    rng=Random(7811)
    for _ in range(400):
        L=rng.randrange(1,1001)
        D=rng.randrange(1,10**8)
        z=Q(1,32)  # exp(-H0/32)
        count=0
        for s in (1,2,4,8,16,32,64,128,256):
            m=rng.randint(0,int((L//s if s<=L else 0)+z**s*D))
            count+=4*s*s*m
        # Sum over all integers bounds the sum over dyadic s.
        assert count<=8*L*L+4*D*z*(1+z)/(1-z)**3
    print("400 quadratic-area sums obey the geometric bound.")


remote_reads()
optional()
dyadic()
