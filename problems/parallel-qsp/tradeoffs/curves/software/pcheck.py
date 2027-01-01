"""Finite tests for signing at individual heights.

Run with python3 -BSO pcheck.py.  The checks of the distance, cutoff,
and orientation identities use rational arithmetic.  The sharpness
examples use integer enclosures of the nonrational root and evaluate
the norm formulas, enumerating all cases at the smaller degrees.
These checks are diagnostics and do not establish the asymptotic theorem.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def require(test, data):
    if not test:
        raise ValueError(data)


def matching():
    count = 0
    # Rational points on the unit circle give the new position exactly.
    for j, side, x, y in product(range(1, 10), (-1, 1),
                                 range(-5, 6), (-2, 0, 3)):
        p = Q(j, 20)
        a = y + side * (1 - p*p) / (1 + p*p)
        b = 2*p / (1 + p*p)
        t = y + side
        require(abs(t-a) <= b, (t, a, b))
        for r, s in ((Q(1, 64), Q(1)), (Q(1, 128), Q(1, 16))):
            ar = (x-a)**2 + r*r
            az = (x-a)**2 + s*s
            tr = (x-t)**2 + r*r
            tz = (x-t)**2 + s*s
            require(ar+b*b-tr == 2*(x-y)*(t-a), (a, b, t, x, y))
            # Exponentiate twice the virtual discrepancy and the signed
            # integral over the whole interval of displacement.
            virtual = ((ar+b*b)/tr) / ((az+b*b)/tz)
            integral = (tr/ar) / (tz/az)
            height = ((ar+b*b)/ar) / ((az+b*b)/az)
            require(virtual * integral == height, (a, b, t, x, y, r, s))
            count += 1
    print("Virtual distances and full erasures", count)


def adverse_examples():
    count = 0
    for k in (Q(1, 4), Q(1, 2), Q(3, 4), Q(999, 1000)):
        s = k / 4
        for r in range(1, 40):
            u = s*k*r/40
            high = (s + k*u)**2
            defect = ((1-u)**2+high)*((1+u)**2+high) - (1+s*s)**2
            require(defect >= 4*u*(s*k-u) > 0, (k, r, defect))
            count += 1
        for m in (2, 5, 8, 32):
            v = Q(1, 2**m)
            ratios = []
            for j in range(1, m+1):
                a = Q(1, 2**j)
                b = k*a/4
                ratios.append(1 + b*b/(a*a+v*v))
            require(prod(ratios) >= (1 + k*k/32)**m, (k, m))
            count += 1
    print("Adverse orientations", count)


def clipped_shift():
    # C=4 and v=1. Check upper bounds before taking logs by
    # |log(X/Y)| <= |X-Y|/min(X,Y) for positive X,Y.
    count = on_projection = 0
    tests = [(Q(j, 4), h) for j in range(-16, 17)
             for h in (Q(0), Q(1, 2**30), Q(1, 16), Q(1), Q(3))
             if Q(j, 4)**2 + h*h <= 16]
    positions = [Q(0)]
    for j in (-28, -5, -3, -1, 0, 1, 2, 3, 4, 10, 35):
        positions.extend((Q(2)**j, -Q(2)**j))
    for t in positions:
        D = abs(t)+1
        z = t*t+1
        for a, h in tests:
            w = (t-a)**2+h*h
            c = max(w, Q(1, 256))
            grad = ((t-a)/w if w > Q(1, 256) else 0) - t/z
            require(abs(grad)*D**2 < 5000, (t, a, h, grad))
            for p in (Q(0), Q(1, 2**40), Q(1, 16), Q(1, 2),
                      Q(3, 4), Q(999, 1000)):
                b2 = z*p
                if w+b2 < D**2/16:
                    continue
                X, Y = (w+b2)*z, (z+b2)*c
                require(abs(X-Y)*D**3 <= 10**6*b2*min(X, Y),
                        (t, a, h, b2, X, Y))
                count += 1
                on_projection += (w == 0)
    require(on_projection > 10, on_projection)
    print("Clipped comparisons", count, "including real coincidences", on_projection)


def algebraic_root(n):
    # Enclose B=(2n)^(1/(n-1)) between consecutive dyadic rationals.
    den = 2**36
    lo, hi = den, 2*den
    target = 2*n*den**(n-1)
    while lo+1 < hi:
        j = (lo+hi)//2
        if j**(n-1) <= target:
            lo = j
        else:
            hi = j
    require(lo**(n-1) <= target <= hi**(n-1), n)
    return Q(lo, den), Q(hi, den)


def sharp_examples():
    from decimal import Decimal, localcontext
    tried = degrees = 0
    for n in list(range(5, 33)) + [47, 64, 127, 128, 255, 512]:
        lo, hi = algebraic_root(n)
        u = Q(1, n**3)
        cs = [u*Q(n+j, n) for j in range(1, n)]
        require(1 < lo <= hi <= 2 and u < cs[0] < cs[-1] < 2*u, n)
        # Compare the maximum on the negative branch with the endpoint
        # value using a rational upper bound for the stationary product.
        upper = (hi + (3+hi)*u)**n * Q(n-1, n)**(n-1) / (n*(1+lo))
        require(upper < 1, (n, "branch maximum"))
        k = n//2
        ratios = [(lo**2+c*c)/(1+c*c) for c in cs]
        require(all(p > q for p, q in zip(ratios, ratios[1:])), n)
        least = prod(ratios[-k:])
        require(least > n, (n, "square-root lower bound"))
        shifted = lo**(2*k)*((1-u)/(1+u))**(2*n)
        require(shifted > n, (n, "distinct projections"))
        if n <= 13:
            for size in sorted({k, n-k}):
                for subset in combinations(ratios, size):
                    require(prod(subset) >= least, (n, subset))
                    tried += 1
        if n in (5, 6, 11, 32, 127, 512):
            high = prod((hi**2+c*c)/(1+c*c) for c in cs[-k:])
            # Display only digits agreeing for both endpoints.
            with localcontext() as ctx:
                ctx.prec = 25
                def root(value):
                    return (Decimal(value.numerator)/Decimal(value.denominator)).sqrt()
                a, b = root(least), root(high)
                digits = 6
                while round(a, digits) != round(b, digits):
                    digits -= 1
                require(digits >= 4, (n, digits))
                print("Degree", n, "least balanced norm ratio", round(a, digits))
        degrees += 1
    print("Positive-height degrees", degrees, "small-degree splits", tried)


if __name__ == "__main__":
    matching()
    adverse_examples()
    clipped_shift()
    sharp_examples()
