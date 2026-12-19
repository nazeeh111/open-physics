#!/usr/bin/env python3
"""Finite controls for A mass gap criterion from four slabs of a Wilson block field.

The lattice fixture uses the quaternion subgroup of SU(2), a one-cell
spatial torus, and the invariant subspace under center, axis and spatial
permutations.  Its heat is compressed to seven orbit variables, then
observed through a noisy binary kernel.  This tests formulas, not the
calibration, field-theoretic estimates or continuum conclusion.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, permutations
from math import fsum, isclose, log, sqrt
from random import Random


def close(a, b, tol=2e-10):
    if not isclose(a, b, rel_tol=tol, abs_tol=tol):
        raise AssertionError((a, b))


def discrete_marginal(law, subset):
    out = defaultdict(float)
    for row, mass in law.items():
        out[tuple(row[j] for j in subset)] += mass
    return out


def conditional_information(law, x, y, z):
    xyz = discrete_marginal(law, x+y+z)
    xz = discrete_marginal(law, x+z)
    yz = discrete_marginal(law, y+z)
    zz = discrete_marginal(law, z)
    a, b = len(x), len(x+y)
    return fsum(p*log((p*zz[key[b:]]) /
                      (xz[key[:a]+key[b:]] * yz[key[a:]]))
                for key, p in xyz.items() if p)


def normalize(vals):
    total = fsum(vals)
    return [v/total for v in vals]


def information_tests():
    # Fine T,Z, middle T,Z,extra, retained T,Z,separator.  The
    # two adjacent transitions contain no duplicate independent draws.
    rng = Random(77372)
    configurations = tuple(product((0, 1), repeat=8))
    count = 0
    for _ in range(16):
        p = normalize([rng.randrange(1, 50) for _ in range(4)])
        draw = lambda: normalize([rng.randrange(1, 50) for _ in range(8)])
        first, second = [draw() for _ in range(4)], [draw() for _ in range(8)]
        law = {}
        for row in configurations:
            u = 2*row[0]+row[1]
            v = 4*row[2]+2*row[3]+row[4]
            z = 4*row[5]+2*row[6]+row[7]
            law[row] = p[u]*first[u][v]*second[v][z]
        close(sum(law.values()), 1)
        cmi = lambda a, b, c: conditional_information(law, a, b, c)
        for i, j, a, b in ((0, 1, 2, 3), (1, 0, 3, 2)):
            U, V, J = (a, 5), (b, 6), (7,)
            cost = cmi(U+(i,), V+(j,), J) - cmi(U, V, J)
            h = cmi((i,), V+(j,), U+J)
            k = cmi(U, (j,), V+J)
            close(cost, h+k)
            # Conditioning on the full middle field screens older data.
            assert h <= cmi((i,), (b, 4, j), (a,))+1e-10
            assert k <= cmi((a, 4), (j,), (b,))+1e-10
            assert cmi((i,), (j,), U+J) <= cmi(U+(i,), V+(j,), J)+1e-10
            count += 1
    return count


def quaternion_mul(p, q):
    # Signed 1,i,j,k encoded as signed integers 1..4.
    tab = ((1, 2, 3, 4), (2, -1, 4, -3),
           (3, -4, -1, 2), (4, 3, -2, -1))
    return (1 if p*q > 0 else -1)*tab[abs(p)-1][abs(q)-1]


def inv(q):
    return q if abs(q) == 1 else -q


def plaquette(a, b, c, d):
    return quaternion_mul(quaternion_mul(a, b), quaternion_mul(inv(c), inv(d)))


def defect(u):
    return {1: 0, -1: 2}.get(u, 1)


def spatial(x):
    return sum(defect(plaquette(x[i], x[j], x[i], x[j]))
               for i, j in ((0, 1), (1, 2), (2, 0)))


def tag(x):
    return tuple(sorted(Counter(abs(q) for q in x if abs(q) > 1).values()))


def quaternion_transfer():
    # With beta=log(8), every weight below is rational. The orientation
    # sum is checked against direct multiplication of four link matrices.
    orbits = defaultdict(list)
    for x in product(range(1, 5), repeat=3):
        orbits[tag(x)].append(x)
    tags = sorted(orbits)
    assert len(tags) == 7
    # Averaging the two signs gives 65/128 on equal axes, 16/128 otherwise.
    def power_weight(x, y):
        half = (spatial(x)+spatial(y))//2
        return Q(1, 8**half) * Q((65**sum(a == b for a, b in zip(x, y))) *
                                  (16**sum(a != b for a, b in zip(x, y))), 128**3)
    elements = tuple(i for i in range(-4, 5) if i != 0)
    for row in tags:
        x = orbits[row][0]
        for col in tags:
            y = orbits[col][-1]
            weighted = []
            for u in elements:
                for signs in product((-1, 1), repeat=3):
                    power = sum(defect(plaquette(a, u, s*b, u))
                                for a, b, s in zip(x, y, signs))
                    power += (spatial(x)+spatial(y))//2
                    weighted.append(Q(1, 8**power))
            assert sum(weighted) / len(weighted) == power_weight(x, y)
    K = [[sum(power_weight(orbits[x][0], y) for y in orbits[z])
          for z in tags] for x in tags]
    for u, a in enumerate(tags):
        for v, b in enumerate(tags):
            assert K[u][v]*len(orbits[a]) == K[v][u]*len(orbits[b])
    # The overall positive scalar cancels in a cycle.
    c = max(map(sum, K))
    return [[float(x/c) for x in row] for row in K]


def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, s)) for s in bt] for r in a]


def bilinear_combination(a, b, c):
    return [[x+c*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def marked(k, p, bit):
    return [[x*(z if bit else 1-z) for x in r] for z, r in zip(p, k)]


def cycle_weight(factors):
    x = factors[0]
    for f in factors[1:]:
        x = mul(x, f)
    return sum(x[i][i] for i in range(len(x)))


def expectation(p, f):
    return fsum(p[key]*f[key] for key in p)


def projection(p, f, i):
    rows, sums = defaultdict(float), defaultdict(float)
    omit = lambda x: x[:i]+x[i+1:]
    for key, mass in p.items():
        rows[omit(key)] += mass
        sums[omit(key)] += mass*f[key]
    return {key: sums[omit(key)]/rows[omit(key)] for key in p}


def gradient(p, f, i):
    g = projection(p, f, i)
    return sqrt(fsum(p[x]*(g[x]-f[x])**2 for x in p))


def clipped(p, i, j, conditioning, c):
    tables = defaultdict(lambda: [0.0]*4)
    for x, mass in p.items():
        tables[tuple(x[k] for k in conditioning)][2*x[i]+x[j]] += mass
    ans = 0
    for row in tables.values():
        a, b, e, d = normalize(row)
        cov = a*d-b*e
        prod_sd = sqrt((a+b)*(e+d)*(a+e)*(b+d))
        # All nonconstant binary tests are affine transformations of a bit.
        ans += 4*sum(row)*max(0.0, abs(cov)-c*prod_sd)
    return ans


def checks_on_observed_transfer():
    k = quaternion_transfer()
    n = 6
    kk = mul(k, k)
    # The derivative at zero of exp(v(K-I)) K^2.
    dk = bilinear_combination(mul(k, kk), kk, -1)
    noise = (.11, .65, .32, .57, .84, .05, .89)
    m = [marked(kk, noise, i) for i in range(2)]
    dm = [marked(dk, noise, i) for i in range(2)]
    z = cycle_weight([kk]*n)
    keys = tuple(product((0, 1), repeat=n))
    law, single, pair = {}, [], {}
    edge = []
    for x in keys:
        seq = [m[i] for i in x]
        law[x] = cycle_weight(seq)/z
        edge.append([cycle_weight(seq[:i]+[dm[x[i]]]+seq[i+1:])/z
                     for i in range(n)])
    close(sum(law.values()), 1)
    for j in range(n):
        s = {x: e[j-1]-e[j] for x, e in zip(keys, edge)}
        close(sum(s.values()), 0)
        single.append(s)
        for y in product((0, 1), repeat=n-1):
            close(sum(s[y[:j]+(b,)+y[j:]] for b in (0, 1)), 0)
    for x, e in zip(keys, edge):
        pair[x] = e[0]-e[3]
        close(pair[x], sum(single[i][x] for i in (1, 2, 3)))
        seq = [m[i] for i in x]
        step = 1e-4
        def moved(t):
            a = list(seq)
            a[0] = bilinear_combination(seq[0], dm[x[0]], t)
            a[3] = bilinear_combination(seq[3], dm[x[3]], -t)
            return cycle_weight(a)/z
        close((moved(step)-moved(-step))/(2*step), pair[x])
    rng = Random(1942)
    count = 0
    remote = conditional_information(law, (1,), (3, 4, 5), (0, 2))
    assert remote > 1e-8, 'The noisy retained process must not be exactly Markov'
    for i, j in permutations(range(n), 2):
        other = tuple(k for k in range(n) if k not in (i, j))
        for c in (0, .007, .11, .49):
            delta = clipped(law, i, j, other, c)
            for _ in range(5):
                f = {x: rng.uniform(-1, 1) for x in keys}
                pf = projection(law, f, j)
                qi = gradient(law, f, i)
                qj = gradient(law, f, j)
                q = gradient(law, pf, i)
                assert q <= qi+c*qj+(2*delta)**.25 + 1e-12
                close(expectation(single[j], pf), 0)
                count += 1
    ancillary = clipped(law, 1, 2, (0, 3), .007)
    full = clipped(law, 1, 2, (0, 3, 4, 5), .007)
    cmi = conditional_information(law, (1, 2), (4, 5), (0, 3))
    assert abs(full-ancillary) <= 9*cmi**.25 + 1e-12
    return count, remote


def green_and_filter():
    count = 0
    for q in (Q(1, 8), Q(1, 3), Q(7, 11), Q(99, 100)):
        c = q/(1+q*q)
        assert 0 < c < Q(1, 2)
        peak = (1+q*q)/(1-q*q)
        for n in range(-22, 23):
            green = lambda k: peak*q**abs(k)
            assert green(n)-c*(green(n-1)+green(n+1)) == int(n == 0)
            count += 1
        for z in (0, q/2, q, (1+q)/2, 1):
            coefficients = [Q(1), -Q(1, 2), Q(3, 11), Q(7, 13)]
            a = sum(t*z**j for j, t in enumerate(coefficients))
            f = sum(x*y*(q*(z**(i+j)-z**(i+j+1)) -
                          (z**(i+j+1)-z**(i+j+2)))
                    for i, x in enumerate(coefficients)
                    for j, y in enumerate(coefficients))
            assert f == a*a*(1-z)*(q-z)
            assert (f < 0) == (q < z < 1)
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    print(f'{information_tests()} two-sided finite information ledgers')
    total, discrepancy = checks_on_observed_transfer()
    print('49 quaternion orbit weights, 64 six-record displacement identities')
    print(f'{total} conditional projection updates')
    print(f'Observed non-Markov conditional information {discrepancy:.6g} nats')
    print(f'{green_and_filter()} exact Green and spectral filter identities')
    print('Finite checks only. No continuum Wilson activation is inferred.')
