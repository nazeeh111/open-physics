"""Full multiset enumeration for small multiplier grids."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt
from program import price
from threshold import log_interval


def direct(d, q, p, u, resolution):
    n = d*q
    scale = 10**15
    r = 1 + F(1, resolution)
    logs = log_interval(r)
    cp2 = F(4*p*(d-p)**2*n, d*d*(n-p))
    lo = hi = count = 0
    powers = []
    j = 0
    # Enumerate all multisets of positive exponents, including the empty
    # multiset. A zero-reward item can always be discarded.
    while p*r**j <= d:
        masses = F(u*u, n)*(r**j - 1)**2
        if masses > u:
            break
        if j:
            powers.append(F(1, (2+1/r**j)**2))
        for size in range(p+1):
            for exps in combinations_with_replacement(range(1, j+1), size):
                energy = u - masses - sum(powers[e-1] for e in exps)
                if energy < 0:
                    continue
                count += 1
                base = isqrt((scale**2*cp2*energy)//1)
                a, b = F(base, scale), F(base+1, scale)
                lo = max(lo, a+sum(exps)*logs[0])
                hi = max(hi, b+sum(exps)*logs[1])
        j += 1
    l, h, idx, _ = price(d, q, p, u, resolution)
    m = min(p, (9*u)//1)
    if not (l <= hi and lo <= h and 0 <= hi-l < F(1,10**12)
            and h-l <= m*logs[1]+F(1,10**12)):
        raise ArithmeticError((d,q,p,u,resolution,idx))
    return count


if __name__ == "__main__":
    cases = candidates = 0
    for d, q in [(5, 3), (12, 2), (20, 9)]:
        for p in range(1, min(d//2, 4)+1):
            for u in [F(1,9), F(1,4), F(49,100), F(4,5), F(p)]:
                for resolution in (1, 2):
                    candidates += direct(d, q, p, u, resolution)
                    cases += 1
    print(f"{cases} grids and {candidates} feasible multiset candidates checked.")
