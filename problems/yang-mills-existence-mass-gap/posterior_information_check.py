"""Independent finite checks for posterior-information.tex, using the standard library.

The small two-dimensional torus exercises the anchored gauge mechanism,
not a physical four-dimensional spectral estimate.
"""
from itertools import product, permutations
from math import log
from random import Random

prime = 1000003
L = 3
n = 2 * L
sites = list(product(range(n), repeat=2))
centers = list(product((0, L), repeat=2))
links = list(product(sites, range(2)))


def advance(x, i, d=1):
    return tuple((r + d * (i == j)) % n for j, r in enumerate(x))


def shift(x, y):
    return tuple((a + b) % n for a, b in zip(x, y))


def path(c, x, y, order):
    u = shift(c, x)
    for i in order:
        a = y[i] - x[i]
        for _ in range(abs(a)):
            if a > 0:
                yield (u, i), 1
                u = advance(u, i)
            else:
                u = advance(u, i, -1)
                yield (u, i), -1
    assert u == shift(c, y)


tree = set()
for c in centers:
    for y in product(range(-1, 2), repeat=2):
        tree.update(e for e, _ in path(c, (0, 0), y, (0, 1)))
free = [e for e in links if e not in tree]
assert len(tree) == 32 and len(free) == 40


def curl(c):
    return {(c, 0): 1, (advance(c, 0), 1): 1,
            (advance(c, 1), 0): -1, (c, 1): -1}


def prediction(c, i, radius):
    """Differentiate the actual anchored all-pairs frame objective at identity.

    The mean-zero frame solves the complete graph Laplacian, with value at y
    equal to the average of transports from all x to y. Subtract the value
    at the root, then use the connector average on the observed coarse link.
    """
    cp = advance(c, i, L)
    patch = list(product(range(-radius, radius + 1), repeat=2))
    result = {e: 0 for e in links}
    for y in patch:
        for x in patch:
            for order in permutations(range(2)):
                for center, s in ((c, 1), (cp, -1)):
                    for end, t in ((y, 1), ((0, 0), -1)):
                        for e, sign in path(center, x, end, order):
                            result[e] += s * t * sign
        for k in range(L):
            result[(advance(shift(c, y), i, k), i)] += 2 * len(patch)
    scale = pow(2 * len(patch)**2, -1, prime)
    return {e: weight * scale % prime for e, weight in result.items()}


def rank(rows, columns):
    basis = {}
    for row in rows:
        v = [row.get(e, 0) % prime for e in columns]
        for i in range(len(v)):
            x = v[i]
            if x:
                if i in basis:
                    v = [(a - x * b) % prime for a, b in zip(v, basis[i])]
                else:
                    basis[i] = [a * pow(x, -1, prime) % prime for a in v]
                    break
    return len(basis)


def gauge_test():
    plaquettes = [curl(c) for c in sites]
    assert rank(plaquettes, free) == 35
    for radius in (1, 2, 3):
        observations = []
        for c in centers:
            for i in range(2):
                q = prediction(c, i, radius)
                observations.append(q)
                cp = advance(c, i, L)
                for z in sites:
                    t = sum(w * ((x == z) - (advance(x, j) == z))
                            for (x, j), w in q.items())
                    assert t % prime == ((z == c) - (z == cp)) % prime
        assert rank(plaquettes + observations, free) == len(free)
        assert rank(plaquettes + observations, links) == len(free)
    print("Anchored gauge passed. Curl rank 35, combined rank 40, 864 gradients.")


def entropy_test():
    rng = Random(902304)
    for _ in range(200):
        weights = [rng.randint(1, 100) for _ in range(32)]
        total = sum(weights)
        h = {}
        for mask in range(32):
            marginal = {}
            for x, v in enumerate(weights):
                marginal[mask & x] = marginal.get(mask & x, 0) + v
            h[mask] = sum((v / total) * log(total / v)
                          for v in marginal.values())

        def info(x, y, z=0):
            return h[x | z] + h[y | z] - h[z] - h[x | y | z]
        a, c, e, f, r = 1, 2, 4, 8, 16
        lhs = info(a, c)
        rhs = (info(e, f) + info(a, f | r, e) + info(c, e | r, f) +
               info(a, c, e | f | r))
        diff = (info(e, c, a) + info(a | e, f, c) +
                info(c, r, e | f) + info(a, r, e | f | c))
        assert lhs <= rhs + 1e-12 and abs(rhs - lhs - diff) < 1e-12
    # The two fine labels can be perfectly correlated while independent of
    # all coarse labels. The remaining fine conditional term is indispensable.
    h = {m: (bool(m & 3) + (m >> 2).bit_count()) * log(2) for m in range(32)}
    assert info(a, c) > 0.69 and info(a, c, e | f | r) > 0.69
    assert abs(info(e, f) + info(a, f | r, e) + info(c, e | r, f)) < 1e-12
    print("Information comparison passed on 200 laws and a missing-term control.")


def trace_test():
    for i in range(1, 50):
        top = 50 + i
        low = 50 - i
        for t in (2, 4, 8, 16):
            a, b = top**(t // 2), low**(t // 2)
            # T=[[50,i],[i,50]], hence T^(t/2) has entries (a +- b)/2.
            z = a * a + b * b
            same = (a + b)**2 / (4 * z)
            diff = (a - b)**2 / (4 * z)
            info = 2 * (same * log(4 * same) + diff * log(4 * diff))
            assert log(z / (a * a)) <= info + 1e-12
            assert a**4 <= a**4 + b**4 <= z**2
    print("Opposite-slice and doubling bounds passed on 196 positive transfers.")


if __name__ == "__main__":
    gauge_test()
    entropy_test()
    trace_test()
