#!/usr/bin/env python3
"""Independent finite checks for the single momentum-density triple.

Run with python3 -ISB one_triple_audit.py. This is the independent
reviewer's numerical program with the local packet-file check removed.
It does not test the interacting rate.
"""

import cmath
import itertools
import math
from fractions import Fraction as F


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def add(*vs):
    return tuple(map(sum, zip(*vs)))


def scale(c, v):
    return tuple(c * a for a in v)


def unit(j):
    return tuple(F(i == j) for i in range(4))


def frames():
    # The same contraction in all slots does not polarize independently.
    def block(a, b):
        return (a[0] * b[1] - a[1] * b[0])

    for z in range(-10, 11):
        check(block((1, z), (1, z)) == 0, "tied contraction")
    check(block((1, 0), (1, 1)) == 1, "independent contraction control")
    # Carry an endpoint in light-cone coordinates. X is a limiting endpoint.
    count = 0
    for a, d, qp, pm, ratio in itertools.product(
            (1, 3, 5), (1, 2, 7), (0, 1, 4), (0, 2, 5), (1, 2, 5)):
        b2 = a * d
        B2 = ratio * b2
        X = F(B2, d)
        mass2 = (qp + a) * pm
        arc = lambda x: (qp + x) * (pm + d - B2 / x)
        check(arc(X) == mass2 + (B2 - b2) * F(pm, d), "endpoint mass")
        check(arc(X) <= ratio * mass2 and arc(X / 2) <= arc(X), "carry")
        if qp == 0:
            check(arc(X + F(1, 1000)) > ratio * mass2, "premature endpoint")
        count += 1
    roots = 0
    for x, y, w in itertools.product((-6, -1, 0, 3, 8),
                                     (-3, -0.25, 0.25, 2), (1/16, 1/8, 3/16)):
        z = complex(x, y)
        xi = cmath.sqrt(z*z + w)
        gap = 2*w*y*y/(abs(z)**2 + w + abs(z*z+w))
        check(abs(xi.imag) < abs(y), "interior tube")
        check(abs(y*y - xi.imag**2 - gap) < 1e-12, "root formula")
        roots += 1
    print(f"frames and continuation: {count} carries, {roots} tube points")


def cap_bound():
    # Four null contractions recover J on either hemisphere.
    T = [[F((i+2)*(j+2) + (i-j)**2, 7) for i in range(4)] for j in range(4)]
    bilinear = lambda v: dot(v, tuple(dot(row, v) for row in T))
    count = 0
    for sign in (-1, 1):
        rings = ((F(3, 5), -sign*F(4, 5)), (F(5, 13), -sign*F(12, 13)))
        terms = []
        for s, c in rings:
            check(s*s+c*c == 1, "null direction")
            terms.append((bilinear((1, s, 0, c))-bilinear((1, -s, 0, c)))/(4*s))
            for h, eps, px, pz in itertools.product(
                    (-1, 1), (F(1, 4), F(1, 16), F(1, 128)), range(-5, 6), range(6)):
                p = (F(px, 5), F(0), sign*F(pz, 5))
                if dot(p, p) > 1:
                    continue
                pn = dot((-h*s, 0, -c), p)
                e1 = ((1+pn)/eps + eps*(1-pn))/2
                p1 = ((1+pn)/eps - eps*(1-pn))/2
                check(e1 <= 1/eps and p1 >= 1/(10*eps), "boost scale")
                check(dot(p, p) - pn*pn <= (10*eps*p1)**2, "angular cap")
                check(e1 - p1 == eps*(1-pn), "null scaling")
                count += 1
        c1, c2 = (r[1] for r in rings)
        check((c2*terms[0] - c1*terms[1])/(c2-c1) == T[0][1], "recover J")
    print(f"vacuum bound: {count} exact boost and angular cap checks")


def multiplier():
    # Cauchy multiplier on integer energies at time log(2). The explicit
    # covariance factorization proves positivity of this finite kernel.
    p = F(1, 2)
    for j, k in itertools.product(range(16), repeat=2):
        gram = p**(j+k) + (1-p*p)*sum(p**(j+k-2*l) for l in range(1, min(j,k)+1))
        check(gram == p**abs(j-k), "Toeplitz Gram")
        if j+k >= 15:
            check(p**15*p**abs(j-(15-k)) == p**(j+k), "sharp sum multiplier")
    check(p**abs(9-7) != p**abs(9+7-15), "difference sign control")
    # Direct sums of normalized Walsh blocks. The two vectors are square
    # summable with squared norms 2^-r per block, but variation sums to infinity.
    for r in range(1, 6):
        N = 4**r
        root = 2**r
        signs = [sum(1 if (j & k).bit_count()%2 == 0 else -1 for j in range(N))
                 for k in range(N)]
        check(signs == [N] + [0]*(N-1), "orthogonal Walsh characters")
        check(F(N*N, root*N*2**r) == 1, "unit variation per block")
    print("sum multiplier: 256 Gram entries, 5 unbounded-variation blocks")


def weak_charge():
    # Synthetic shell weights scale as E^6. A unit norm vector supported on
    # a successively smaller cut can be weakly null without being norm null.
    for L in (2, 4, 16, 256):
        weight = F(1, L**6)
        check(L**6*weight == 1 and L**3*weight <= F(1, L), "weak shell limit")
    for N in (1, 4, 16, 64):
        square = sum(F(1, 8**abs(i-j)) for i in range(N) for j in range(N))/N**2
        check(square <= F(9, 7*N), "scale average")
    # Opposite signs would erase every third moment while preserving both
    # second moments, but reverse the common charge law in the second phase.
    def data(amplitude):
        return amplitude**2, amplitude**3, amplitude**3 - amplitude**2

    plus, minus = data(1), data(-1)
    check(plus[0] == minus[0] and plus[1]+minus[1] == 0, "signed mixture")
    check(plus[2] == 0 and minus[2] != 0, "common charge required")
    print("weak charge: 4 shell scales, 4 scale averages, opposite-sign control")


def progression():
    # T acts by a derivative plus an atom. The derivative of x^r matters.
    x = F(3, 5)
    T = lambda k: (k*x**(k-1) + 2*x**k)
    cases = 0
    for j, k in itertools.product(range(7), range(8)):
        r = 2**j
        q = 2*r
        n = r + q*k
        y = x**q
        weight = (r*x**(r-1) + 2*x**r)*y**k
        derivative = x**r*k*y**(k-1)*q*x**(q-1)
        check(T(n) == weight+derivative, "weighted pushforward")
        check(T(n) != derivative+2*x**r*y**k, "missing weight derivative")
        check(n & -n == r, "partition")
        cases += 1
    # Put any finite list of offsets in the zero set of the leading block.
    # q_i and p_i have fixed but distinct spatial momenta, with total energy m+2.
    for m in range(1, 7):
        z = [F(2*j+1, 2*j+2) for j in range(m+1)]
        coeff = [F(0), F(1)]
        for root in z[:-1]:
            coeff = [a-root*b for a,b in zip([0]+coeff, coeff+[0])]
        for n in range(1, 2**(m+1)):
            j = (n & -n).bit_length()-1
            u = z[j]
            signal = sum(coeff[i]*u**i*F(1, 2)**(i*n+(m+2-i)*n)
                         for i in range(1, m+2))
            check((signal == 0) == (j < m), "offset alias")
            check(signal*2**((m+2)*n) == u*math.prod(u-r for r in z[:-1]), "edge")
    # A small signed overlap with the lower energy is visible only after limits.
    for n in (1, 2, 12, 31):
        moment = lambda N: F(1, 4)**n + F(1, N)*F(1, 2)**n
        check(moment(2**n) == 2*F(1, 4)**n, "cutoff crossover")
    print(f"signed inversion: {cases} derivative moments, 6 finite-offset traps")


def conjugate(a):
    return (a[0], -a[1], -a[2], -a[3])


def product(a, b):
    w, x, y, z = a
    r, i, j, k = b
    return (w*r-x*i-y*j-z*k, w*i+x*r+y*k-z*j,
            w*j-x*k+y*r+z*i, w*k+x*j-y*i+z*r)


def clover(seed):
    links = {}
    zero = (0, 0, 0, 0)
    special = (zero, 0)

    def link(key):
        if key not in links:
            # Unit quaternions by rational stereographic projection.
            m = len(links)+seed
            xyz = tuple(F((m**j+11*j*m+3*j*j)%43-21, 23) for j in (2, 3, 5))
            s = dot(xyz, xyz)
            links[key] = scale(1/(1+s), (1-s, *scale(2, xyz)))
        return links[key]

    def square(a, b, i, j):
        v, start = unit(0), zero
        for axis, direction in ((a, i), (b, j), (a, -i), (b, -j)):
            end = add(start, scale(direction, unit(axis)))
            e = link((start if direction == 1 else end, axis))
            v = product(v, e if direction == 1 else conjugate(e))
            start = end
        check(start == zero and dot(v, v) == 1, "unit plaquette")
        return v

    def skew(a, b, reflect):
        terms = []
        for i,j in itertools.product((-1, 1), repeat=2):
            v = square(a, b, i*reflect if a == 0 else i, j)
            terms.append(scale(F(i*j, 4), (0, *v[1:])))
        return add(*terms)

    def values(u, reflect=1):
        links[special] = u
        R = square(0, 2, 1, 1)[0]
        D = sum(square(0, k, 1, j)[0] for k in (1, 2, 3) for j in (-1, 1))
        Y = sum(dot(skew(0, k, reflect), skew(1, k, reflect)) for k in (2, 3))
        return R,D,Y

    u = scale(F(1, 2), (1, 1, -1, 1))
    actual = values(u)
    Y = actual[2]
    check(values(u, -1)[2] == -Y and 0 < abs(Y) < 2, "time-odd clover")
    check(len(links) == 44, "event size")
    coeff, intercept = [], []
    for i in range(4):
        a,b = values(unit(i)), values(scale(-1, unit(i)))
        coeff.append(scale(F(1, 2), add(a, scale(-1, b))))
        intercept.append(scale(F(1, 2), add(a, b)))
    check(len(set(intercept)) == 1, "affine intercept")
    r, d, y = zip(*coeff)
    check(add(intercept[0], tuple(dot(w, u) for w in (r,d,y))) == actual, "affine clover")
    perp = lambda a,b: add(a,scale(-dot(a,b)/dot(b,b), b))
    y0 = perp(y,d)
    r0 = perp(perp(r,d),y0)
    u0 = perp(perp(u,d),y0)
    check(dot(r0,r0) > 0 and dot(u0,u0) > 0, "circle rank")
    # Test a circle with independent orientation, no sampling of the Wilson law.
    N = 4096
    phase = math.acos(float(dot(r0,u0))/math.sqrt(float(dot(r0,r0)*dot(u0,u0))))
    threshold = math.sin(math.pi*float(Y)/4)
    mean = sum(1 if math.cos(2*math.pi*k/N+phase) <= threshold else -1
               for k in range(N))/N
    check(abs(mean-float(Y)/2) <= 2/N, "conditional circle mean")
    return float(Y)/2, mean


def readings():
    rows = [clover(seed) for seed in (2, 13, 29)]
    a, b = zip(*rows)
    check(abs(math.prod(a)-math.prod(b)) <= 6/4096, "three conditional means")
    check(abs(math.prod(a)) < 1, "configuration square control")
    # In the earlier draft the unfiltered word in reversed order was i times
    # the conjugate triple. It is real before the complex linear combination.
    coeff = (1+2j, -1j, -3+1j)
    A = (2j, -3j, 4j)
    raw = lambda u: tuple(1j*v.conjugate() for v in u)
    check(dot(coeff, raw(A)) == -1j*dot(coeff, A), "slab orientation")
    z = (2j+1, -3j, 4j)
    check(abs(dot(coeff, raw(z))) != abs(dot(coeff, z)), "reality needed")
    for c in (F(-1, 4), F(3, 2), F(-9)):
        pair = F(7, 5)*c**2
        triple = F(4, 3)*c**3
        check(triple**2/pair**3 == F(4, 3)**2/F(7, 5)**3, "six calibrated slots")
    print("Wilson controls: 3 SU(2) neighborhoods, 44 links each, 4096 circle nodes each")


def main():
    frames()
    cap_bound()
    multiplier()
    weak_charge()
    progression()
    readings()
    print("PASS. Finite algebra and diagnostics only.")


if __name__ == "__main__":
    main()
