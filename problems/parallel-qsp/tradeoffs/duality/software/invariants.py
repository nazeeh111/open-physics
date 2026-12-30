"""Finite checks of the color, count, rounding and dual identities.

These exact tests exercise algebraic parts of the proof. They do not
replace the analytic estimates, the compactness argument or the theorem.
No third-party packages are needed.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, prod
from random import Random


def check(condition):
    if not condition:
        raise ArithmeticError("invariant failed")


def cycles():
    total = 0
    for k in range(2, 11):
        for low in combinations_with_replacement(range(5), k):
            v = list(reversed(low))
            initial = v[:]
            cap = max(1, v[0] - v[-1])
            start = v.index(v[-1])
            for j in range(2*k):
                v[(start+j) % k] += 1
                check(all(a >= b for a, b in zip(v, v[1:])))
                check(v[0] - v[-1] <= cap)
                total += 1
            check(v == [x+2 for x in initial])
    return total


def gaps():
    """Count the extra zero from a bad end or an intervening sign change."""
    total = 0
    for d in range(1, 8):
        for signs in product((-1, 1), repeat=2*d):
            disks = sum(1 + int(l < 0) + int(r > 0)
                        for l, r in zip(signs[::2], signs[1::2]))
            crossings = sum(r*l < 0 for r, l in zip(signs[1::2], signs[2::2]))
            check(disks + crossings >= 2*d - 1)
            total += 1
    return total


def shells():
    """Dyadic hard radii measured in units of log 2."""
    total = 0
    for k in range(2, 10):
        scales = sorted((5*i*i + 13*i + 2) % 31 for i in range(33))
        for offset in range(k):
            labels = [(i+offset) % k for i in range(len(scales))]
            for p, q in product(range(k), repeat=2):
                if p >= q:
                    continue
                signs = [(a == p) - (a == q) for a in labels]
                cumulative = [sum(v for v, s in zip(signs, scales) if s <= t)
                              for t in range(32)]
                check(min(cumulative) >= -1 and max(cumulative) <= 1)
                check(min(cumulative)*max(cumulative) >= 0)
                for h, H, distance in product((0, 3, 10), (15, 25, 32), (0, 5, 26)):
                    exact = sum(v*(max(H, distance, s) - max(h, distance, s))
                                for v, s in zip(signs, scales))
                    check(exact == sum(cumulative[max(h, distance):H]))
                    total += 1
    return total


def random_moves():
    """Check the exponential majorant for seven-entry moment moves."""
    rng = Random(189)
    direction = [(-1)**j * comb(6, j) for j in range(7)]
    points = [(F(i, 7), F(i*i, 49)) for i in range(7)]
    for a, b in ((0,0), (1,0), (0,1), (2,0), (1,1), (0,2)):
        check(sum(d*(x**a)*(y**b) for d, (x,y) in zip(direction, points)) == 0)
    C = 64
    total = 0
    for _ in range(160):
        p = [F(rng.randrange(1,100), 100) for _ in range(7)]
        c = [F(rng.randrange(-100,101), 10**6) for _ in range(7)]
        choices = []
        for sign in (1, -1):
            step = min(((1-q) if sign*d > 0 else q)/abs(d)
                       for q, d in zip(p, direction))
            change = [sign*step*d for d in direction]
            new = [q+v for q, v in zip(p, change)]
            check(all(0 <= q <= 1 for q in new) and any(q in (0,1) for q in new))
            A = sum((t+C*t*t*(1-2*q))*v-C*t*t*v*v for t,q,v in zip(c,p,change))
            check(abs(A) <= 1 and A*A <= C*sum(t*t*v*v for t,v in zip(c,change)))
            choices.append((step, 1+A+A*A))
            total += 1
        (s1, x1), (s2, x2) = choices
        check(s2*x1 + s1*x2 <= s1 + s2)
    return total


def green():
    """One exact nonsmoothed test of the sign in the Green identity.

    F=log|(v-a)/(v-b)| and the hinge is (log s-F)_+, 0<s<1.
    Its transition measure is uniform in arg((v-a)/(v-b)).
    Exponentiate the identity for a rational function with real divisor.
    Jensen on |w|=s after w=(v-a)/(v-b) gives each max on the right.
    """
    total, product_checks = 0, 0
    for a, b in ((F(-1), F(1)), (F(1, 4), F(5, 8)), (F(0), F(-2))):
        for s in (F(1, 5), F(1, 2), F(3, 4)):
            for j in range(1, 101):
                zeros = (F(2*j+1, 17), F(-3*j-4, 19), F(j, 23))
                poles = (F(-j, 29), F(j+3, 31))
                if any(v == a or v == b for v in zeros+poles):
                    continue
                def quotient(fn):
                    return prod(fn(v) for v in zeros)/prod(fn(v) for v in poles)
                lhs = quotient(lambda v: max(1, s*abs(b-v)/abs(a-v)))
                rhs = (quotient(lambda v: max(abs(a-v), s*abs(b-v))) /
                       quotient(lambda v: abs(a-v)))
                check(lhs == rhs)
                total += 1
                # The product on w^N=s^N, pulled back to v by the Mobius
                # map, is computable exactly without complex rounding.
                if all(4*min(abs(a-v), s*abs(b-v)) <= 3*max(abs(a-v), s*abs(b-v))
                       for v in zeros+poles):
                    N = 128
                    sampled = quotient(lambda v: abs((a-v)**N - (s*(b-v))**N)/(1-s**N))
                    predicted = (lhs*quotient(lambda v: abs(a-v)))**N
                    check(abs(sampled/predicted-1) < F(1, 10**12))
                    product_checks += 1
    print("finite contour products", product_checks)
    return total


def poles():
    """Bracket zeros relative to physical poles for a small rational family.

    At an endpoint H=(1-v^2)(N/(v-1)+M/(v+2))-eta*v
    has no pole at 1. For sites ±2 and a conjugate pair ±ia use
    H/v=(1-v^2)(2M/(v^2-4)+N/(v^2+a^2))-eta.
    """
    total = 0
    for j in range(3, 27):
        a = F(1, 2**j)
        N = 2**j
        M = 8*N/(a*a)
        for eta in (F(1, 100), F(1, 10)):
            f = lambda x: -N*(x+1) + (1-x*x)*M/(x+2) - eta*x
            check(f(1-a) > 0 > f(1) and f(-2+a) < 0 < f(-1))
            # Multiplying by x+2 gives a quadratic, so both zeros are accounted for.
            g = lambda t: (1-t)*(2*M*(t+a*a)+N*(t-4))-eta*(t-4)*(t+a*a)
            check(g(-a*a) < 0 < g(0) and g(1) > 0 > g(4))
            # In the disk |v|<a*2, there are three zeros (0 and a conjugate
            # pair) and two simple poles, regardless of N.
            total += 2
    return total


def main():
    for name, test in (("cyclic prefixes", cycles),
                       ("gap sign patterns", gaps),
                       ("shell integrals", shells),
                       ("moment moves", random_moves),
                       ("rational Green identities", green),
                       ("local divisor counts", poles)):
        print(name, test())


if __name__ == "__main__":
    main()
