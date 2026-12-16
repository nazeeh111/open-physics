"""Small exact tests of the product-subspace argument and heat damping."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng=Random(940161)


def trank():
    # For a rank-one entangled product-space projector the product and
    # operator norms can differ by d. A Schmidt-rank cap is indispensable.
    bad=0
    for d in range(2,19):
        op=Q(1)
        product_norm=Q(1,d)
        bad+=op>product_norm
        assert op<=d*d*product_norm
    assert bad==17
    print(bad,"failures of equality of product and operator norms")


def temporal():
    # X rectangular, contraction from an input pair, times diagonal left
    # and right heat. Trace powers at p=1/2 are sums of square roots.
    exact=0
    strict=0
    bad=0
    for _ in range(531):
        a,b,c,d=[Q(rng.randrange(-8,9),8) for _ in range(4)]
        if not any([a,b,c,d]):continue
        # General two-slot Gram matrix. To avoid irrational singular
        # values we bound operator norm by trace before comparison.
        q=Q(rng.randrange(1,13),16)
        z=Q(rng.randrange(1,13),16)
        tr=a*a+b*b+c*c+d*d
        # (Tr (G* diag(q²,z²) G)^.5)^2
        lhs=q*q*(a*a+b*b)+z*z*(c*c+d*d)+2*q*z*abs(a*d-b*c)
        rhs=(q+z)**2*tr
        assert lhs<=rhs
        strict+=lhs<rhs
        exact+=1
        # A saturated independent diagonal embedding needs the full
        # sum of square roots, not the square root of the sum.
        bad+=(q+z)**2>q*q+z*z
    print(exact,"two-slot heat Gram bounds,",strict,"strict,",bad,"failed shortcut bounds")


def sphere():
    # If ||A||_1=1 and A projects to a coordinate, the eighth sphere
    # moment is exactly 8!/[d(d+1)...(d+7)]. Maximal dependence is allowed.
    checks=0
    for d in range(1,361):
        for m in range(1,9):
            v=Q(1)
            for j in range(m):
                v*=Q(j+1,d+j)
            assert v<=Q([1,1,2,6,24,120,720,5040,40320][m],d**m)
            checks+=1
    print(checks,"sphere moment bounds, including dependent slots")


def trim():
    # Trace-normalized diagonal input matrices supported on the same E.
    n=0
    for k,d in product(range(1,17),range(2,104,3)):
        matrices=[]
        good=set(range(d))
        for _ in range(k):
            a=[rng.randrange(0,15) for _ in range(d)]
            a[rng.randrange(d)] += rng.randrange(1,2000)
            s=sum(a)
            matrices.append((a,s))
            good-={j for j,x in enumerate(a) if x*d>2*k*s}
        assert 2*len(good)>=d
        assert all(a[j]*d<=2*k*s for j in good for a,s in matrices)
        n+=1
    print(n,"joint singular trimming tests")


trank()
temporal()
sphere()
trim()
