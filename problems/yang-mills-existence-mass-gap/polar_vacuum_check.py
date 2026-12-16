"""Discrete controls for support of the phase law and nested periods."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def run():
    choices = absent = essential = 0
    for ratios in product([3,5,7,11], repeat=4):
        divisors = {1}
        c = 1
        for x in ratios:
            c = max(c, Q(x,max(divisors)))
            divisors |= {x*d for d in divisors}
        m = prod(ratios)
        for target in range(2,32,2):
            P = 4*97
            n = max(d for d in divisors if d <= Q(P,2*target))
            s = Q(P,2*n)
            assert target <= s <= c*target
            assert (s*m/2).denominator == 1
            assert P/s == 2*n
            absent += (P % (2*target) != 0)
            choices += 1
    # Atomic approximants to a full-support law. Finite powers see a
    # tiny leading component only once the power is sufficiently high.
    for k,m in product(range(1,30),[5,10,20,60]):
        p = Q(1,2**k)
        v = p + (1-p)*Q(1,2)**m
        assert v >= p and v <= 1
        assert Q(1,2)**m <= v
        # If the top value is allowed only at a null discontinuity
        # then no power can see it.
        assert (0*1**m+1*Q(1,2)**m) < 1
        essential += 1
    print(choices,"divisible adaptations,",absent,
          "fixed-length divisibility failures,",essential,"support tests")

if __name__ == "__main__":
    run()
