"""Finite controls for diagonal integration, pressure powers and recursion."""
from fractions import Fraction as Q
from itertools import product


def diagonal():
    # A sharp example with E={0,1}, non-uniform reference m and
    # a density d independent of the remaining arguments.
    total = 0
    for M, a, z in product(range(1,8), (1,Q(5,4),Q(19,7)), (2,3,4,5)):
        mass = [Q(1,z),1-Q(1,z)]
        d = [Q(z,2),Q(z,2*z-2)]
        assert sum(x*y for x,y in zip(mass,d)) == 1
        def q(u):
            out = Q(1)
            for i in u:
                out *= a*d[i]
            return out
        for j in range(1,M+1):
            for u in ([0]*(M-j),[1]*(M-j)):
                for v in ([1]*(M-j),[0]*(M-j)):
                    for x,y in product(range(2),repeat=2):
                        assert q([x]+u)*q([y]+v) == a*a*q(u)*q(v)*d[y]*d[x]
        assert all(q([x]*M)==(a*d[x])**M for x in range(2))
        assert sum(mass[x]*a*d[x] for x in range(2)) == a
        total+=1
    return total


def powers():
    # Integral interpolation powers. Multiplying the Wilson kernel by
    # a common scalar must cancel in the normalized-trace identity.
    cases = 0
    for P in (4,8,12,16,20,24):
        for t in range(4,P//2+1,2):
            for f in (Q(1,5),Q(2,3),Q(3,2)):
                r = (Q(1),Q(2,3),Q(1,4),Q(1,9))
                def W(u):
                    return sum(lam**u for lam in r)
                def Z(u):
                    return f**u*W(u)
                discrepancy = Z(t)**P/Z(P)**t
                assert discrepancy == W(t)**P/W(P)**t
                assert discrepancy >= W(t)**(P-t)
                assert discrepancy**2 >= W(t)**P
                # Different transfer scalar at the two sizes breaks the bound.
                assert (Q(1,2)**t*Z(t))**P/Z(P)**t < 1
                cases+=1
    return cases


def corners():
    cases = 0
    for v,r,P in product(range(2,16,2),range(4,26,2),range(8,42,4)):
        if not v<=r<=P or v==P:
            continue
        theta = Q(P*(r-v),r*(P-v))
        assert 0 <= theta <= 1
        assert theta/P+(1-theta)/v==Q(1,r)
        assert 1-theta**4 <= 4*(1-theta)
        if v==4:
            assert 1-theta**4<=Q(16,r)
        cases+=1
    return cases


if __name__=="__main__":
    print(diagonal(), "sharp pointwise diagonal examples")
    print(powers(), "thermal powers with common and changed prefactors")
    print(corners(), "interpolated pressure corner and endpoint checks")
