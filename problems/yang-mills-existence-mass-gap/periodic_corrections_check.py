"""Finite checks for Finite-period corrections and vacuum thresholds.

All checks are exact over rational numbers. No assertion about a limiting
Wilson correlation follows from these finite cases.
"""
from fractions import Fraction as Q
from math import comb, prod


def folded_strips():
    # A nonsymmetric strip kernel and its transpose in the transfer basis.
    lam = [Q(1), Q(4, 5), Q(3, 7)]
    f = [[Q(2), Q(5), Q(-1)], [Q(1), Q(-3), Q(2)], [Q(4), Q(-1), Q(0)]]
    periods = [16, 20, 32, 40, 56]
    count = 0
    for period in periods:
        perimeter = period - 8
        z = sum(v**period for v in lam)
        ixs = [(i, j) for i in range(3) for j in range(3)]

        def response(s, transpose):
            return sum((f[j][i] if transpose else f[i][j])**2
                       * lam[i]**(2+s) * lam[j]**(period-6-s)
                       for i, j in ixs) / z

        measure = {}
        for i, j in ixs:
            x = lam[i] / lam[j]
            w = f[i][j]**2 * lam[i]**2 * lam[j]**(period-6) / z
            if x > 1:
                w *= x**perimeter
                x = 1/x
            measure[x] = measure.get(x, 0) + w
        assert response(0, False) != response(perimeter, False)
        for j in range(perimeter + 1):
            assert response(j, False) == response(perimeter-j, True)
            t = response(j, False) + response(j, True)
            assert t == sum(w*(x**j+x**(perimeter-j)) for x, w in measure.items())
            count += 1
    return count


def triple_distance():
    count = zeros = positive = 0
    for i in range(1, 17):
        for j in range(i, 17):
            for k in range(j, 17):
                a, b, c = Q(i), Q(j), Q(k)
                delta = 2*b*b-a*(a+c)
                denom = 3*a+4*b+c
                t = max(0, delta)/denom
                assert 2*t <= b-a
                for f in [0, Q(1, 3), 1]:
                    u = f*t
                    assert 2*(b-u)**2-(a+u)*(a+c+2*u) == delta-u*denom
                if t > 0:
                    positive += 1
                    x = (b-t)/(a+t)
                    assert x >= 1 and (a+t)*(2*x*x-1) == c+t
                elif b > a:
                    zeros += 1
                    mean = b/a
                    second = (a+c)/(2*a)
                    v = mean + (second - mean**2)/(mean-1)
                    p = (mean-1)/(v-1)
                    assert 0 <= p <= 1
                    assert p*v+1-p == mean and p*v*v+1-p == second
                count += 1
    assert positive and zeros
    # A zero atom can suppress the unfiltered defect at high energy.
    def c(j):
        return 1+Q(1, 4)**j

    def d(j):
        return c(j)-2*c(j+1)+c(j+2)

    for j in range(5, 40):
        assert 2*c(j-1)**2 < c(j)*(c(j)+c(j-2))
        a, b, k = d(j), d(j-1), d(j-2)
        assert (2*b*b-a*(a+k))/(3*a+4*b+k) == (b-a)/7
    return count, positive, zeros


def cardinal(n, r, z):
    radii = [1-Q(2*j, r) for j in range(1, n+1)]
    b = prod((z+x)/(1+x*z) for x in radii)
    weights = []
    for j, x in enumerate(radii, start=1):
        inv = prod((1-x*y)/(y-x) for y in radii if y != x)
        assert 2*abs(inv) <= comb(n, j)*comb(n+j, j)
        weights.append(b*(1-x*x)*inv/(z+x))
    assert sum(weights) == 1-b*prod(radii)
    assert sum(map(abs, weights)) <= 8**n
    return weights


def signs():
    count = 0
    for n, r in [(48, 192), (50, 208), (64, 324), (70, 400), (96, 768)]:
        assert 4*n <= r and n*(n+1) >= 12*r
        for u in [Q(1, 5), Q(1, 3)]:
            left = cardinal(n, r, -u)
            right = cardinal(n, r, u)
            for j, (lo, hi) in enumerate(zip(left, right), start=1):
                assert (hi-lo)*(-1)**(n-j) > 0
                count += 1
    # Without a size condition the one-sided sign can be reversed.
    assert cardinal(2, 1024, Q(1, 3))[1] < cardinal(2, 1024, -Q(1, 3))[1]
    return count


def solve(matrix, rhs):
    a = [list(row)+[b] for row, b in zip(matrix, rhs)]
    for i in range(len(a)):
        k = next(k for k in range(i, len(a)) if a[k][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(a)):
            if i != j:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def matched_weights(a, n, r, derivatives):
    # Solve for g(x)=sum_k b_k x^k with x=exp(-E), including its
    # constant term. For derivatives the common gamma factor cancels.
    assert r >= 64*a*(n+1)**2
    ix = range(n+1)

    def h(j, k):
        if derivatives:
            return Q(1, 1+k)**(a+j)+(-1)**j*Q(1, 1+r+k)**(a+j)
        return Q(1, 1+j+k)**a+Q(1, 1+r-j+k)**a
    matrix = [[h(j, k) for k in ix] for j in ix]
    rhs = [Q(1) if derivatives else Q(1, 1+j)**a for j in ix]
    coeffs = solve(matrix, rhs)
    # Exact Bernstein coefficients certify the two bounds on [0,1].
    bernstein = [sum(coeffs[k]*Q(comb(i, k), comb(n, k))
                     for k in range(i+1)) for i in ix]
    assert min(bernstein) >= Q(1, 2) and max(bernstein) <= Q(3, 2)
    for j in ix:
        assert sum(h(j, k)*coeffs[k] for k in ix) == rhs[j]
    for x in (Q(2, 3), Q(1, 2), Q(1, 5)):
        assert sum(b*x**k for k, b in enumerate(coeffs)) == sum(
            u*comb(n, k)*x**k*(1-x)**(n-k) for k, u in enumerate(bernstein))
    return n+1


def scales():
    # e > 5/2.  The 11th power argument only uses these upper bounds.
    assert 2**96*(3**11+1)*Q(2, 5)**128 < Q(1, 8)
    assert 8**11*Q(2, 5)**256 < Q(1, 2)
    for j in range(13, 80):
        r = 3*2**j
        lo, hi = 0, r
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**2 >= 64*r:
                hi = mid
            else:
                lo = mid
        n = 2*hi
        assert n*(n+1) >= 256*r and 4*n <= r
        assert Q(3, 4)*2**11 > 1


def main():
    print("paired strip lags", folded_strips())
    print("monotone triples, positive defect, strict interior mean", *triple_distance())
    print("alternating coefficients", signs())
    matches = sum(matched_weights(a, n, 64*a*(n+1)**2, False)
                  for a in [1, 2, 4, 8] for n in [1, 2, 3, 4])
    derivs = sum(matched_weights(a, n, 2**26, True)
                 for a in [1, 2, 4, 8] for n in [1, 2, 3, 4])
    print("exact grid moments", matches, "exact derivatives", derivs)
    scales()
    print("67 dyadic scales, absorption constants and record inequality verified")


if __name__ == "__main__":
    main()
