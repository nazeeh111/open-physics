"""Finite controls for the local spectral factor construction.

The Laurent identities, probability order and finite counts use exact
arithmetic. The endpoint integral check is a separate numerical comparison.
There is no Yang-Mills simulation or spectral inference in this program.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, cos, exp, pi, sin


# Real Laurent coefficients. A triple is (circle frequency, row, column).
def collect(entries):
    out = {}
    for key, value in entries:
        out[key] = out.get(key, 0) + value
    return {k: F(v) for k, v in out.items() if v}


def mul(a, b):
    return collect(((i+j, r, s), x*y)
                   for (i, r, k), x in a.items()
                   for (j, l, s), y in b.items() if k == l)


def adj(a):
    return {(i*-1, s, r): x for (i, r, s), x in a.items()}


def add(a, b, scale=1):
    return collect([*a.items(), *((k, scale*v) for k, v in b.items())])


def project(a):
    return {k: (v if k[0] else v/2) for k, v in a.items() if k[0] >= 0}


def covariant(a, e):
    # (d/dx - i ad_H)/i in unit angular frequency.
    return collect(((j, r, s), (j - e[r] + e[s])*v)
                   for (j, r, s), v in a.items())


def trajectory(b, z, m):
    # Continuous positive path from I to the symbol of I+a*z^m E_12.
    # Rational parametrization makes sqrt(1+b(1-b)*a^2) rational.
    a = 2*z/(1-z*z*b*(1-b))
    d = (1+z*z*b*(1-b))/(1-z*z*b*(1-b))
    assert d*d == 1+b*(1-b)*a*a
    unit = {(0, 0, 0): F(1), (0, 1, 1): F(1)}
    delta = {(0, 1, 1): a*a, (m, 0, 1): a, (-m, 1, 0): a}
    X = add(unit, delta, b)
    Y = collect([((0, 0, 0), 1), ((0, 1, 1), d), ((m, 0, 1), b*a)])
    J = collect([((0, 0, 0), 1), ((0, 1, 1), 1/d), ((m, 0, 1), -b*a/d)])
    assert mul(Y, J) == mul(J, Y) == unit
    assert mul(adj(Y), Y) == X
    if b:
        assert mul(Y, adj(Y)) != X
    # Differentiate at b keeping a fixed.
    derivative = collect([((m, 0, 1), a), ((0, 1, 1), (1-2*b)*a*a/(2*d))])
    W = mul(mul(adj(J), delta), J)
    P = project(W)
    assert add(P, adj(P)) == W
    assert mul(P, Y) == derivative
    assert add(mul(adj(derivative), Y), mul(adj(Y), derivative)) == delta
    E = (F(1, 5), F(11, 7))
    T = mul(covariant(Y, E), J)
    assert add(T, adj(T), -1) == mul(mul(adj(J), covariant(X, E)), J)
    swap = {(0, 0, 1): F(1), (0, 1, 0): F(1)}
    assert mul(adj(swap), swap) == unit
    assert mul(covariant(swap, E), swap) != covariant(unit, E)


def floor_cases():
    # Correlated input, then tilt by an entire product.
    configs = list(product((0, 1), repeat=6))
    count = 0
    for level, tilt in product((4, 6, 9, 15), range(5)):
        e = F(1, 2**level)
        delta = e*e
        r = F(tilt + 1, tilt + 2)
        c, s = (1-r*r)/(1+r*r), 2*r/(1+r*r)
        assert c*c+s*s == 1
        # For a rotation times diag(1,e) on e_1, the changed law of
        # Y*Y reads delta. The transformed input gives a different value.
        assert delta*c*c+s*s > delta
        masses = [F(1 + (j*17 + tilt*11) % 29) for j in range(len(configs))]
        norm = sum(masses)
        prob = [a/norm for a in masses]
        z = [delta**sum(v) for v in configs]
        Z = sum(a*b for a, b in zip(prob, z))
        tilted = [a*b/Z for a, b in zip(prob, z)]
        assert sum(tilted) == 1
        assert sum(a/b for a, b in zip(tilted, z)) == 1/Z
        for j in range(6):
            floor = sum(a * (1 if v[j] else delta)
                        for a, v in zip(tilted, configs))
            other = sum(a * delta**(sum(v) - v[j])
                        for a, v in zip(prob, configs))
            assert floor == delta*other/Z
            success = sum(a*delta**(sum(v)-v[j]) * (1-v[j])*(1-delta)
                          for a, v in zip(prob, configs))
            assert success/Z == 1-floor
            count += 1
    return count


def endpoint(d, n, m=1024):
    # Compare the positive-frequency formula at an antipodal point
    # with direct integration of the differentiated Schwarz kernel.
    # A log modulus with a smooth plateau with support in |x| < 20*n on the 80*n circle.
    def bump(x):
        if x <= 4:
            return 1.
        if x >= 20:
            return 0.
        a, b = exp(-16/(x-4)), exp(-16/(20-x))
        return b/(a+b)
    length = 80*n
    data = []
    for j in range(m):
        x = (j+0.5-m/2)/m
        a = bump(80*abs(x))
        if a:
            data.append((2*pi*x, a*d/2))
    quad = sum(f/sin((pi-t)/2)**2 for t, f in data)*pi/(length*m)
    # Abel damping on the inner circle is removed here by using a
    # rapidly converging finite Fourier sum of a smooth scalar function.
    series = 0.
    for k in range(1, m//3):
        real = sum(f*cos(k*t) for t, f in data)/m
        series += 2*k*(-1)**k*real
    series *= -2*pi/length
    assert quad > 0.001*d/n
    assert abs(series-quad) < 1.e-6*quad, (d, n, quad, series)
    return quad*n/d


def main():
    total = 0
    for b, z, m in product(range(9), range(1, 7), (1, 2, 5, 16)):
        trajectory(F(b, 8), F(z, 8), m)
        total += 1
    print(total, "exact noncommuting Laurent paths")
    print(floor_cases(), "exact conditioned marginal identities")
    # Exact finite check of the Hamming acceptance bound after clearing
    # all denominators for illustrative thresholds.
    for n in range(3, 50):
        k = (n-1)//2
        mass = sum(comb(n, j) for j in range(k+1))
        assert mass*k**k*(n-k)**(n-k) <= n**n
    print("47 Hamming bounds")
    ratios = [endpoint(d, n) for d in (4, 8, 16, 32) for n in (8, 32, 128)]
    print("12 numerical derivative comparisons", min(ratios), max(ratios))
    print("Finite tests only. No continuum lower bound follows.")


if __name__ == "__main__":
    main()
