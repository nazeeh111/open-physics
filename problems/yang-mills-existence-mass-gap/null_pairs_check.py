"""Independent scalar checks for the endpoint and two-variable arguments.

These tests use formal coefficients, exact rational spacetime vectors
and elementary bounds. They do not implement the field reconstruction.
"""
from fractions import Fraction as Q
from itertools import product
from math import sqrt, hypot, isclose
from random import Random


def dot(x, y):
    return x[0]*y[0] - sum(a*b for a, b in zip(x[1:], y[1:]))


def shifted(x, y, c=1):
    return tuple(a+c*b for a, b in zip(x, y))


def endpoint():
    # Start with future null p and a nonparallel causal q. The limiting
    # displacement is parallel to p. Perturb it toward time by a rational
    # amount. Enforce the exact new spacelike length via light-cone coordinates.
    count = 0
    for s, a, v, B in product((Q(1, 10), Q(1, 2), Q(1)),
                              (Q(1, 7), Q(2)), (Q(0), Q(1, 5)), (5, 10, 30)):
        p = (s, s, 0, 0)
        q = ((a+v/a)/2, (v/a-a)/2, 0, 0)
        k = shifted(p, q, -1)
        assert dot(q, q) == v and dot(p, p) == 0
        b2 = 2*s*a-v
        if b2 <= 0:
            continue
        assert dot(k, k) == -b2 and b2 < B*B
        d = -k[0]+k[1]
        # On the -B^2 hyperbola use x=K^0+K^1. Then K^0-K^1=-B^2/x.
        def arc(x):
            return ((x-Q(B*B)/x)/2, (x+Q(B*B)/x)/2, 0, 0)

        entry = Q(B*B)/d
        left = (k[0]+k[1])/2
        right = entry*(1+Q(1, 100*B**2))
        for K, sign in [(arc(left), -1), (arc(right), 1)]:
            assert dot(K, K) == -B**2
            l = shifted(K, k, -1)
            assert sign*l[0] > 0 and dot(l, l) > 0
        assert dot(shifted(q, arc(entry)), shifted(q, arc(entry))) == 0
        vals = []
        for j in range(17):
            K = arc((j*right+(16-j)*left)/16)
            x = shifted(q, K)
            vals.append(dot(x, x))
        assert all(x < y for x, y in zip(vals, vals[1:]))
        assert 0 < vals[-1] < Q(1, 20)
        count += 1
    return count


def angular():
    # Choose an axis from six lines by a difference of two absolute
    # components. A small cap of exterior vectors can use the same line.
    rng = Random(35702)
    n = 0
    for _ in range(512):
        u = [rng.uniform(-1, 1) for _ in range(3)]
        norm = hypot(*u)
        e = [x/norm for x in u]
        axes = [(1, x, 0) for x in (-1, 1)] + [(1, 0, x) for x in (-1, 1)]
        axes += [(0, 1, x) for x in (-1, 1)]
        cost = min(abs(sum(x*y for x, y in zip(axis, e)))/sqrt(2) for axis in axes)
        assert cost <= 0.5/sqrt(2)
        assert cost + 0.1 < 0.5
        n += 1
    # The ball at time 9/2 enforces a positive uniform separation.
    lo, hi = Q(89, 20), Q(91, 20)
    assert hi**2-lo**2 < 1 and Q(9, 4)+Q(1, 20) < 2*lo/3
    assert 2*Q(7, 6) - Q(1, 8) - 1 > 1
    # Without angular separation, two collinear null endpoints can coincide
    # in invariant mass although the time separation is strictly positive.
    assert dot((Q(7, 2), Q(7, 2), 0), (Q(7, 2), Q(7, 2), 0)) == 0
    return n


def coefficients():
    # Exact Chebyshev reconstruction by Laurent polynomials. On [mu,d],
    # w=c+h*(z+1/z)/2. A pole at zero has coefficients in geometric
    # progression. The critical decay is exactly the ellipse through zero.
    n = 0
    for j in (2, 3, 7, 30):
        d, mu = Q(1, 128), Q(1, 128*j*j)
        c, h = (d+mu)/2, (d-mu)/2
        ratio = Q(j-1, j+1)
        a = 1/ratio
        assert (a+1/a)/2 == c/h
        assert (a-1)**2/(a+1)**2 == mu/d

        def pole(k):
            return (-ratio)**abs(k)/(d/j)
        for k in range(-24, 25):
            val = c*pole(k) + h/2*(pole(k-1)+pole(k+1))
            assert val == int(k == 0)
            n += 1
        # At zero the series for 1/w cannot converge, even at degree 80.
        assert pole(80)*(a**80+a**(-80))/2 >= Q(1, 2)/(d/j)

        # Analytic control on a wider ellipse does converge at zero.
        better = a+1
        q = -1/better
        new_c = h*(better+1/better)/2
        norm = h*(better-1/better)/2
        got = 1+sum(q**k*((-a)**k+(-a)**(-k)) for k in range(1, 81))
        error = abs(got/norm - 1/(new_c-c))
        assert error <= 2*(a/better)**81/(1-a/better)/norm
    return n


def massive():
    # The lower envelope has two branches. Compare to inversion of the
    # spatial triangle bound without using the claimed formula in the search.
    n = 0
    for tau, B, m in product((0.125, 1, 8, 90), (0.5, 1, 3), (0, 0.125, 1, 4)):
        R = hypot(tau, B)
        def reach(e):
            return sqrt((e-m)*(e+m)) + sqrt((e+tau-m)*(e+tau+m))
        lo, hi = m, m+R
        for _ in range(90):
            x = (lo+hi)/2
            if reach(x) >= R:
                hi = x
            else:
                lo = x
        expected = m if 2*m*tau >= B*B else (R*hypot(1, 2*m/B)-tau)/2
        assert isclose(hi, expected, abs_tol=1e-11)
        if m:
            assert hi > (R-tau)/2
        n += 1
    return n


if __name__ == "__main__":
    print("Chronological endpoint cases", endpoint())
    print("Angular lines and cut comparisons", angular())
    print("Exact coefficient identities and pole controls", coefficients())
    print("Massive energy minimization", massive())
