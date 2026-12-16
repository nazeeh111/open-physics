"""Quantitative continuation and contraction diagnostics for the detector manuscript."""
from fractions import Fraction as F
from itertools import product
from math import pi, atan, log1p

# A+b*i in rational arithmetic.
def add(z,w): return z[0]+w[0],z[1]+w[1]
def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def conj(z): return z[0],-z[1]
def inv(z):
    n = z[0]**2+z[1]**2
    return z[0]/n, -z[1]/n


def rational_kernel():
    def gram(t,v): return mul((2,0),inv((F(2),t-v)))
    def b(t,R,sign=1):
        return mul((t-R,0),inv((t-R,F(2*sign))))
    count = incorrect = 0
    for i,j,k in product(range(-6,7),repeat=3):
        t,v,R = F(i,3),F(j,5),F(k,4)
        def lhs(sign):
            coeff = add((1,0),mul((-1,0),mul(conj(b(t,R,sign)),b(v,R,sign))))
            return mul(coeff,gram(t,v))
        rhs = mul(gram(t,R),gram(R,v))
        assert lhs(1) == rhs
        incorrect += lhs(-1) != rhs
        count += 1
    assert incorrect > 0
    # The h~sqrt(n) transition is already visible in the fixed overlap.
    for n in (100,10000,1000000):
        assert 1 < n*log1p(4/n)/2 < 2
        assert 0 < n*log1p(4/n**2)/2 < 3/n
    print(f"Matched {count} rational complex kernels, rejected {incorrect} sign reversals")


def arcs():
    cases = 0
    for size in (7, 11, 17):
        for mi in range(1,size):
            first = set((size-2+j)%size for j in range(mi))
            for mj in range(mi,size):
                for center in range(size):
                    second = set((center+j)%size for j in range(mj))
                    differences = {(v-u)%size for u in first for v in second}
                    assert len(differences) <= 2*mj
                    for u,v in product(first,second):
                        assert sum((u+t)%size==v for t in differences)==1
                    cases += 1
    print(f"Verified {cases} difference-arc coverings, including wrapping arcs")


def poisson():
    cases = 0
    for d,u,v in product([0,.1,1,2,10,100],[1/16,.25,.5,1],[1,2,3,100]):
        q=2*u*v/(pi*((d+u)**2+v*v))
        p=(atan((d+u)/v)-atan((d-u)/v))/pi
        assert q <= p+1e-14 and p <= 9*q
        cases += 1
    print(f"Poisson controls passed at {cases} scales")


if __name__ == "__main__":
    rational_kernel()
    arcs()
    poisson()
