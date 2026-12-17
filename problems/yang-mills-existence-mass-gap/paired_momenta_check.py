#!/usr/bin/env python3
"""Finite controls for Pairs of Fourier modes and levels at zero spatial momentum.

Run with python3 -IB -S paired_momenta_check.py. No external dependencies.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import ceil, prod


def heat_budget():
    count = unbounded = 0
    for k in (2, 3, 4):
        for widths in product((1, 3), repeat=k):
            for slack in product((0, 2, 51, 999), repeat=k):
                gaps = [2 * max(widths[i], widths[(i + 1) % k]) + slack[i]
                        for i in range(k)]
                n = sum(gaps)
                orders = [Q(2*n, gaps[i-1]+gaps[i]) for i in range(k)]
                assert sum(1/x for x in orders) == 1
                for i, (w, p) in enumerate(zip(widths, orders)):
                    left = Q(gaps[i-1]-w, 2)
                    right = Q(gaps[i]-w, 2)
                    assert min(left, right) >= 0 and left + right + w == n/p
                    q = 2 * ceil(p/2)
                    assert 2 <= p <= q <= 2*p and q*w <= n
                    count += 1
                    unbounded = max(unbounded, p)
    # Unbalanced reflected trace lengths can violate the naive normalization.
    failures = 0
    for n in range(5, 36):
        for delta in range(1, n-1):
            def trace(j):
                return 1 + Q(3, 4)**j
            assert trace(n-delta) * trace(n+delta) > trace(n)**2
            failures += 1
    print(count, "heat assignments, largest order", unbounded)
    print(failures, "failures of unequal-period trace normalization")


def clipped_transition():
    ntested = 0
    for a in range(1, 41):
        for b in range(1, 16):
            for k in range(13):
                z = Q(k, 12)
                loss = z**a * (1-z**b)
                assert loss <= Q(b, a+1) <= Q(b, a)
                ntested += 1
    print(ntested, "exact clipped transition tests")


def root_sum(table):
    """Evaluate rational coefficient sums at a nontrivial nth root.

    For these sums the coefficients of all nonconstant powers coincide.
    """
    assert len(set(table[1:])) == 1
    return table[0] - table[1]


def rademacher_pair(n, p, q, r):
    """Direct fourth moment on one circle for two coupled sign layers.

    At each site X,Y have E X=E Y=0, E XY=r. Distinct sites are independent.
    For E X_i X_j Y_k Y_l the nonzero index patterns are i=j,k=l and,
    when i!=j, (k,l)=(i,j) or (j,i). The code sums the characters exactly.
    """
    table = [Q(0)]*n
    for i, j in product(range(n), repeat=2):
        # i indexes the repeated X site, j the repeated Y site.
        table[0] += 1
        if i != j:
            for k, l in ((i,j), (j,i)):
                table[(p*(i-j)-q*(k-l)) % n] += r*r
    actual = root_sum(table)/n**2
    predicted = 1 + r*r*((p == q) + ((p+q) % n == 0) - Q(2,n))
    assert actual == predicted
    return actual


def crossed_pairings():
    count = 0
    for n in (5, 7, 11, 13):
        for r in (Q(0), Q(1,2), Q(1)):
            for p, q in product(range(1,n),repeat=2):
                rademacher_pair(n, p, q, r)
                count += 1
    print(count, "exact circle fourth moments including sign reversals")
    # A bounded field on the three-torus is the product of three independent
    # one-dimensional sign fields. Its spatial Fourier modes factor. In the
    # reflected second layer take the listed time correlations.
    rs = (Q(2,3), Q(3,4), Q(4,5))
    c2 = prod(rs)**2
    mixed = prod(1+r*r for r in rs)-1-c2
    assert mixed > 0
    for n in (7, 13, 31):
        momenta = [(1,2,3),(2,3,1),(3,1,2)]
        G = [[prod(rademacher_pair(n,p[i],q[i],rs[i]) for i in range(3))
              for q in momenta] for p in momenta]
        d, off = G[0][:2]
        assert all(G[i][i] == d for i in range(3))
        assert all(G[i][j] == G[j][i] == off for i,j in combinations(range(3),2))
        assert d-off >= c2 and off >= 0
        assert d-off < mixed+c2
    print("squared two-point value", c2, "extra limiting mixed terms", mixed)
    # A Gaussian law of variance 1 would have fourth moment 2. This field has
    # limit 2^3. Its axis averages of suitable pair products do not concentrate.
    fourth = [rademacher_pair(n,1,1,Q(1))**3 for n in (7,13,31)]
    assert 2 < fourth[0] < fourth[1] < fourth[2] < 8
    print("three-axis same-mode fourth moment tends to 8 instead of 2")


def periodic_chain_cumulants():
    # Trace the sign-layer chain in the constant/alternating basis for arbitrary
    # gaps. Each sign flips those two basis lines. The expansion includes
    # coincident positions and the closing gap on the ring.
    count = 0
    for r in (Q(1, 4), Q(2, 3), Q(7, 8)):
        for n in range(1, 11):
            def c(x):
                return (r**x+r**(n-x))/(1+r**n)
            for a,b,d in product(range(n+1), repeat=3):
                e = n-a-b-d
                if e < 0:
                    continue
                fourth = (r**(a+d)+r**(b+e))/(1+r**n)
                crossed = c(a+b)*c(b+d)
                assert fourth-c(a)*c(d)-c(b)*c(e)-crossed == -2*crossed
                count += 1
    print(count, "exact periodic sign chain cumulants")


def total_variation():
    # The extra sum is paid after restriction to a spectral subset, exactly
    # as in the conditional endpoint comparison.
    count = 0
    for n in (9, 13, 27):
        for j in range(1, (n-1)//2+1):
            for r in (Q(1,4), Q(1,2), Q(3,4), Q(15,16)):
                for retained in ((0,), (0,1)):
                    z = sum((1,r)[i]**n for i in retained)
                    diag = sum((1,r)[i]**(n-j) for i in retained)/(2*z)
                    top = min((1,r)[i] for i in retained)
                    assert Q(1,2) <= diag <= top**(-j)/2
                    diff = Q(0)
                    for x,y in product(range(2),repeat=2):
                        kernel = (1 + (-1)**(x+y)*r**j)/2
                        exterior = sum((1,r)[i]**(n-j)*(-1)**(i*(x+y))
                                       for i in retained)/(2*z)
                        assert exterior <= diag
                        diff += kernel*abs(exterior-Q(1,2))
                    assert diff <= 2*(top**(-j)-1)
                    count += 1
    print(count, "two-state interval comparisons")



def balanced_counts():
    from collections import Counter
    total = removed = 0
    for r,m in product((1,2,3),range(2,8)):
        one = Counter(map(sum,product(range(m),repeat=r)))
        scalar = sum(v*v for v in one.values())
        count = scalar**3
        assert m**(6*r) <= count * (r*(m-1)+1)**3
        assert count <= m**(3*(2*r-1))
        actual = 0
        shared = 0
        for coords in product(range(m),repeat=2*r):
            if sum(coords[:r]) != sum(coords[r:]):
                continue
            actual += 1
            if coords[0] == coords[r]:
                shared += 1
        assert actual**3 == count
        if r == 1:
            assert shared**3 == count
        else:
            assert shared**3 <= m**(3*(2*r-2))
            removed += 1
        total += 1
    print(total, "balanced tuple counts,", removed, "exceptional set bounds")


def trace_fourier_test():
    # A finite one-dimensional version of the all-crossing operator. The
    # arithmetic uses h=L/n and unitary normalization on both sides.
    from cmath import exp, pi
    worst = 0.0
    checked = 0
    for n, L in product((5,7,13), (3,11)):
        h = L/n
        root = exp(2j*pi/n)
        p = [root**(i*i+1) for i in range(n)]
        q = [0.7*root**(3*i+2) for i in range(n)]
        phi = [1.0,0.5,0.25]+[0.0]*(n-3)
        corr = [sum(phi[i]*phi[(i+j)%n] for i in range(n)) for j in range(n)]
        K = [t/corr[0] for t in corr]
        D = [[(L/n**2)*sum(root**(a*x-b*y)*K[(x-y)%n]*p[x]*q[y]
                             for x,y in product(range(n),repeat=2))
               for b in range(n)] for a in range(n)]
        recovered = [[sum(D[a][b]*root**(-a*x+b*y)
                          for a,b in product(range(n),repeat=2))/n
                      for y in range(n)] for x in range(n)]
        for x,y in product(range(n),repeat=2):
            err = abs(recovered[x][y] - h*K[(x-y)%n]*p[x]*q[y])
            worst = max(worst,err)
            checked += 1
        # A principal submatrix of a tensor product can have repeated entries
        # of the tuple. Its ordered multi-indices must remain distinct.
        tuples = [(a,b,a,b) for a,b in product(range(3),repeat=2)]
        z = [root**(j*j+3*j) for j in range(len(tuples))]
        out = []
        for u in tuples:
            val = 0j
            for c,v in zip(z,tuples):
                val += c*prod(D[i][j] for i,j in zip(u[:2],v[:2])) * \
                    prod(D[i][j].conjugate() for i,j in zip(u[2:],v[2:]))
            out.append(val)
        assert sum(abs(v)**2 for v in out) <= (h*sum(K))**8 * len(tuples) + 1e-11
    assert worst < 1e-11
    print(checked, "Fourier matrix entries, maximum error", format(worst,'.3g'))


if __name__ == "__main__":
    heat_budget()
    clipped_transition()
    crossed_pairings()
    periodic_chain_cumulants()
    total_variation()
    balanced_counts()
    trace_fourier_test()
