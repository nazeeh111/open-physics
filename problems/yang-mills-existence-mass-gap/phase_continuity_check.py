"""Exact controls for the positive-power and simultaneous clipping proofs."""
from fractions import Fraction as Q
from random import Random
from itertools import product


def run():
    rng = Random(12468)
    power = bad = clips = tested_grids = 0
    for dim in range(2,9):
        for _ in range(12):
            # x_i are squared magnitudes, b_i eigenvalues of L*L.
            x = [rng.randrange(1,7) for _ in range(dim)]
            b = [rng.randrange(9) for _ in range(dim)]
            moment = lambda n: sum(u*v**n for u,v in zip(x,b))
            for k in range(1,20):
                assert moment(1)**(2*k) <= moment(0)**(2*k-1)*moment(2*k)
                if moment(1)**(2*k) > moment(0)**(2*k-1)*moment(k):
                    bad += 1
                power += 1
    # Pointwise polynomial error criterion on singular values.
    for K,j,r in product(range(1,13), range(1,61), range(-3,4)):
        x = Q(K*j,60)
        e = Q(1,11)
        target = Q(1)/max(1,x)
        y = target+Q(r,3)*e/K
        v = x*y/(1+e)
        assert abs(v)<=1
        if x<=1:
            assert abs(v-x)<=2*e
        clips += 1
    # Nested denominators can have gaps. Check the grid inequality used
    # for all earlier real interpolation nodes and the short common pad.
    for ratios in product([3,5,7],repeat=6):
        M = [1]
        for r in ratios:
            M.append(M[-1]*r)
        d = Q(1,4)
        small = next(m for m in M if m>=8*(1+d**-2))
        gamma = Q((small+15)//16,small)
        assert d/4 <= gamma <= d/2
        for n in range(2,20):
            m = next(m for m in M if m>=8*(n+d**-2))
            assert m%small==0 and (2*gamma)**2*m>=1
            tested_grids += 1
    assert bad > 100
    print(power,"positive powers,",bad,"too few factors detected,",
          clips,"singular-value tests,",tested_grids,"nested grids")


if __name__ == "__main__":
    run()
