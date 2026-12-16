#!/usr/bin/env python3
"""Independent finite controls for logarithmic-cooling.tex, Python 3.

The seed and finite-volume choices follow the independent proof review.
The trace inequalities are tested on real matrices, including degeneracies.
The last table sums the entire scalar Brillouin zone including signs and
permutations. No row is a numerical estimate of the Yang--Mills gap.
"""
from itertools import combinations_with_replacement
from math import asinh, comb, exp, fsum, log, log1p, pi, sin, sqrt

state = 0x51A31E45


def draw():
    global state
    state = (1664525*state + 1013904223) % 2**32
    return state / 2**32


def mul(a, b):
    cols = list(zip(*b))
    return [[fsum(u*v for u, v in zip(row, col)) for col in cols] for row in a]


def finite_transfers():
    L, w, t, T, k, q = 32, 1, 4, 6, 2, 0.3
    cases = moment_tests = 0
    max_residual = max_difference = 0.
    for n in (2, 4, 8, 17):
        for j in range(30):
            energies = [0. if i == 0 or (i == 1 and j%2 == 0)
                        else 1e-4 if i == 2 else 4*draw() for i in range(n)]
            W = [[2*draw()-1 for _ in range(n)] for _ in range(n)]
            def Z(s):
                return fsum(exp(-s*e) for e in energies)

            def term(i, f, lag):
                return W[f][i]**2 * exp(-(L-2*w-lag)*energies[i]-lag*energies[f]) / Z(L)

            def corr(lag):
                return fsum(term(i,f,lag) for i in range(n) for f in range(n))

            gram = mul(list(zip(*W)), W)
            fourth = mul(gram, gram)
            quantity = fsum(fourth[i][i]*exp(-(L-4*w)*energies[i])
                             for i in range(n)) / Z(L)
            upper = fsum(term(i,f,t) for i in range(n) for f in range(n)
                         if energies[f]-energies[i] > k*q+1)
            old = fsum(term(i,f,t) for i in range(n) for f in range(n)
                       if energies[i] > 1)
            assert upper <= corr(1)*exp(-(t-1)*(k*q+1)) + 1e-15
            assert old <= sqrt(quantity*Z(T))*exp(-(L-2*t-T)/2) + 1e-15
            for p in (2, 4, 6, 8):
                heat = [exp(-(L/p-w)*e) for e in energies]
                middle = [[gram[i][l]*heat[i]*heat[l]
                           for l in range(n)] for i in range(n)]
                first, second = middle, gram
                for _ in range(p//2-1):
                    first, second = mul(first, middle), mul(second, gram)
                left = fsum(first[i][i] for i in range(n))
                right = fsum(second[i][i]*exp(-(L-p*w)*energies[i]) for i in range(n))
                max_residual = max(max_residual, (left-right)/max(1., right))
                moment_tests += 1
            for order in (1,2):
                direct = fsum(W[f][i]**2 * (exp(-energies[i])-exp(-energies[f]))**(4*order)
                              * exp(-(L-2*w-4*order-t)*energies[i]-t*energies[f])/Z(L)
                              for i in range(n) for f in range(n))
                expanded = fsum((-1)**i*comb(4*order, i)*corr(t+i)
                                for i in range(4*order+1))
                max_difference = max(max_difference, abs(direct-expanded)/max(1., corr(t)))
            cases += 1
    assert max_residual < 5e-13 and max_difference < 5e-12
    print("transfer cases", cases, "one-sided inequalities", moment_tests,
          "largest scaled residuals", max_residual, max_difference)


def scalar():
    for L, cutoff, reference in (
            (8,2,(.68078,1.33496e-4)), (16,3,(.71268,2.41262e-5)),
            (32,4,(.75845,4.34383e-6)), (48,5,(1.08845,1.60168e-6)),
            (64,6,(1.48070,8.80571e-7))):
        n = L*cutoff
        times = [round(c*log(L)*cutoff)/cutoff for c in (1.5, 4.5)]
        kinetic = [(2*cutoff*sin(pi*i/n))**2 for i in range(n//2+1)]
        mult = [1 if i in (0,n//2) else 2 for i in range(n//2+1)]
        count = 0
        sums = [0., 0.]
        for i,j,k in combinations_with_replacement(range(n//2+1),3):
            ways = 1 if i == k else 3 if i == j or j == k else 6
            ways *= mult[i]*mult[j]*mult[k]
            count += ways
            omega = sqrt(1+kinetic[i]+kinetic[j]+kinetic[k])
            energy = 2*cutoff*asinh(omega/(2*cutoff))
            for h, time in enumerate(times):
                x = exp(-time*energy)
                sums[h] += ways*(log1p(x)-log1p(-x))
        estimates = [x/log(L) for x in sums]
        assert count == n**3
        assert all(abs(x-y) < 2e-5*y for x,y in zip(estimates, reference)), estimates
        print("scalar", L, cutoff, count, *estimates)


if __name__ == "__main__":
    finite_transfers()
    scalar()

