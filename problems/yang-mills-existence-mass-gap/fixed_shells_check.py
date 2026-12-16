"""Combinatorial, record and erasure diagnostics for fixed-shells.tex."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import sqrt, factorial, fsum
from random import Random


def moment_checks():
    # Ordered distinct sums by direct enumeration and elementary polynomials.
    rng = Random(7919)
    checks = 0
    for p in (2, 4, 6):
        for n in range(2, 8):
            for _ in range(8):
                x = [rng.randrange(-10, 11) for _ in range(n)]
                ep = [1]+[0]*p
                for a in x:
                    for j in range(p, 0, -1):
                        ep[j] += a*ep[j-1]
                v = sum(product_of(x[i] for i in perm) for perm in permutations(range(n), p))
                assert v == factorial(p)*ep[p]
                # Inclusion-exclusion gives at most (2^(p choose 2)-1)
                # terms of size <= max(|s1|^(p-2)s2, s2^(p/2)).
                s, b = sum(x), sum(a*a for a in x)
                cost = 2**(p*(p-1)//2)-1
                assert abs(s**p-v) <= cost*max(s**(p-2)*b, b**(p//2))
                checks += 1
    print("Signed distinct-power controls", checks)


def product_of(seq):
    out = 1
    for x in seq:
        out *= x
    return out


def graph_checks():
    points = [(0,0,0,0), (3,-1,0,0), (1,0,0,0),
              (0,0,2,1), (0,1,0,0), (1,1,0,0)]
    n = len(points)
    def dist2(i, j):
        return sum((x-y)**2 for x, y in zip(points[i], points[j]))
    L = [[dist2(i, j)**(-1.5) if i != j else 0
          for j in range(n)] for i in range(n)]
    bound = max(max(map(sum, L)), sqrt(sum(x*x for row in L for x in row)))
    count = 0
    for p in (2, 3, 4):
        direct = sum(product_of(max(L[x][y] for y in z) for x in z)
                     for z in permutations(range(n), p))
        total = 0.
        for graph in product(*[[j for j in range(p) if i != j] for i in range(p)]):
            term = fsum(product_of(L[z[i]][z[j]] for i, j in enumerate(graph))
                        for z in product(range(n), repeat=p))
            assert term <= bound**p + 1.e-8
            total += term
            count += 1
        assert direct <= total + 1.e-8
    print("Functional graphs including 2-cycles", count)


def plateaus():
    # Worst-case predictions with a single abrupt loss, and smooth profiles.
    checks = 0
    for gamma in (.25, .5, .875, .95):
        q = 2*(4-2*gamma)/(1-gamma)
        beta = (gamma+1-(4-2*gamma)/q)/2
        T = 2.**80
        ratios = [gamma+(1-gamma)*i/400 for i in range(401)]
        for r in ratios[::20]:
            costs = [2*gamma if i <= r else 4. for i in ratios]
            j = max(range(len(ratios)), key=lambda i: q*ratios[i]-costs[i])
            b = ratios[j]
            assert b >= beta
            assert costs[j]-2*gamma <= b*(4-2*gamma)+1.e-12
            assert all(costs[j]-costs[i] <= q*(b-ratios[i])+1.e-12
                       for i in range(j+1))
            checks += 1
        assert T**beta > T**gamma
    print("Weighted record inequalities", checks)


def erasure():
    # Mean variance lost under product erasure for every binary function
    # on three sites. The sharp test is a one-site function.
    points = list(product((0, 1), repeat=3))
    checks = 0
    for delta in (Q(1, 8), Q(1, 4), Q(1, 2)):
        for mask in range(256):
            values = {x: (mask >> i) & 1 for i, x in enumerate(points)}
            m = Q(sum(values.values()), 8)
            lost = 0
            for kept in points:
                w = (1-delta)**sum(kept)*delta**(3-sum(kept))
                groups = {}
                for x in points:
                    k = tuple(a*b for a, b in zip(x, kept))
                    groups.setdefault(k, []).append(values[x])
                for g in groups.values():
                    p = Q(sum(g), len(g))
                    lost += w*Q(len(g), 8)*p*(1-p)
            assert lost >= delta*m*(1-m)
            if mask == 15:
                assert lost == delta*m*(1-m)
            checks += 1
    print("Exact product erasure controls", checks)


def hazards():
    # N chosen minimally so high labels cost at most half the disagreement.
    for n in range(1, 128):
        u = Q(1, 2**n)
        N = 1
        while 2*Q(1, 2**(7*N)) > u/2:
            N += 1
        loss = Q(1, 2**N)*(u-2*Q(1, 2**(7*N)))
        assert loss**7 >= u**8/2**16
    # k=2^t, k log_2 k used for the refresh scale. A valid variant
    # of the continuous log choice. The test probability is bounded
    # via the first two terms of inclusion-exclusion.
    checks = 0
    for t in (128, 256, 512, 1024):
        k = 2**t
        N = t+t.bit_length()-1
        n = (k//2)**3
        w = Q(1, 2**(7*(N-1)))
        p_lower = n*w-n*(n-1)*w*w/2
        assert p_lower >= Q(1, k**5)
        assert n*w < Q(1, k**4)
        assert k*2*n*w*Q(1, 2**N) <= 3*p_lower/t
        checks += 1
    print("Coupling exponents and shell probabilities checked", 127+checks)


if __name__ == "__main__":
    moment_checks()
    graph_checks()
    plateaus()
    erasure()
    hazards()
