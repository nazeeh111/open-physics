"""Exact controls for the parity spectrum and finite power-sum argument."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def parity(n, x):
    return Q(1, 2)*prod((1+x**s)**(prod(n)//s) + (1-x**s)**(prod(n)//s)
                        for s in n)


def power_sum(n, x, i):
    vi = prod(n)//n[i]
    z = 0
    high = 0
    for signs in product([-1,1], repeat=len(n)-1):
        ids = [j for j in range(len(n)) if j != i]
        y = prod((1+s*x**n[j])**(vi//n[j]) for j,s in zip(ids,signs))
        for k in range(0,vi+1,2):
            term = comb(vi,k)*(y*x**k)**n[i]
            z += term
            if k:
                high += term
    return z,high


def polynomial(b):
    c = [0,1]
    for root in set(b):
        for _ in (1,2):
            ans = [0]*(len(c)+1)
            for j,v in enumerate(c):
                ans[j] -= root*v
                ans[j+1] += v
            c = ans
    return c


def checks():
    spectrum = lower = future = 0
    for n in [(2,3),(2,3,4),(2,2,3,4),(3,2,3,3)]:
        for x,i in product([Q(1,2),Q(2,3)],range(len(n))):
            full,high = power_sum(n,x,i)
            assert parity(n,x) == full
            assert high > 0
            spectrum += 1
    for b in [(1,1),(1,1,0),(1,1,Q(1,2)),(1,1,Q(3,4),Q(3,4),0)]:
        c = polynomial(b)
        for s in range(1,17):
            e = Q(1,2)**s
            zs = (1+e,1-e)+b[2:]
            P = lambda z: z*prod((z-v)**2 for v in set(b))
            errors = [sum(z**m-v**m for z,v in zip(zs,b)) for m in range(len(c))]
            # All power sums have error O(e²), but the leading normalized
            # weight changes by e. No linear control without extra assumptions.
            assert all(0 <= err <= 2**m*e**2 for m,err in enumerate(errors))
            assert sum(P(z) for z in zs) == sum(x*y for x,y in zip(c,errors))
            assert sum(P(z) for z in zs) >= e**2 * prod((1-v)**2 for v in set(b) if v < 1)
            assert zs[0]-1 == e
            lower += 1
    for t0 in (1,7,17):
        for end in range(t0+5,t0+43):
            phi = lambda t: Q(9,10)**(t//4) / (1+t)
            v = lambda t: Q(11,10)**t * phi(t)
            choice = min(range(t0,end+1), key=v)
            for s in range(end-choice+1):
                assert phi(choice+s)/phi(choice) >= Q(10,11)**s
                future += 1
    print(spectrum, "parity spectra,", lower, "power sum examples,", future,
          "future minimum inequalities")


if __name__ == "__main__":
    checks()
