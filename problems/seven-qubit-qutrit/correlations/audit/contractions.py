"""Exact tests of the tensor formulas on states with known amplitudes.

This script tests the contraction identities and bounds used *before*
detection is imposed. Its states do not purport to encode a qutrit.
All real and imaginary parts are integers, with a common normalization
suppressed. No numerical linear algebra packages are used.
"""

from itertools import combinations, permutations, product
from math import prod


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


sites = range(7)
axes = (0, 1, 2)  # X, Y, Z
edges = tuple(combinations(sites, 2))
triples = tuple(combinations(sites, 3))
perms = tuple(permutations(axes))
sign = {p: (-1) ** sum(p[i] > p[j] for i, j in combinations(axes, 2)) for p in perms}


def bit_label(sites_used, directions):
    x = sum(1 << i for i, j in zip(sites_used, directions) if j != 2)
    z = sum(1 << i for i, j in zip(sites_used, directions) if j != 0)
    return x + (z << 7)


def masks(n):
    return [
        bit_label(i, j) for i in combinations(sites, n) for j in product(axes, repeat=n)
    ]


S1, S2, S3 = (masks(n) for n in (1, 2, 3))


def exponent(q):
    return (q & (q >> 7) & 127).bit_count()


def phase(p, q):
    return (
        exponent(p) + exponent(q) + 2 * ((p >> 7) & q).bit_count() - exponent(p ^ q)
    ) % 4


def average(psi, q):
    real = imag = 0
    x = q & 127
    z = q >> 7
    for i, (a, b) in psi.items():
        c, d = psi.get(i ^ x, (0, 0))
        t = 1 - 2 * ((z & i).bit_count() % 2)
        real += t * (a * c + b * d)
        imag += t * (b * c - a * d)
    e = exponent(q) % 4
    check((imag if e % 2 == 0 else real) == 0, "Hermiticity")
    return (real, -imag, -real, imag)[e]


def multiply(left, right, third):
    """Trace of three Pauli series divided by 128."""
    real = imag = 0
    for p, a in left.items():
        if not a:
            continue
        for q, b in right.items():
            c = third.get(p ^ q, 0)
            if c and b:
                f = phase(p, q)
                term = a * b * c * (1 if f < 2 else -1)
                if f % 2:
                    imag += term
                else:
                    real += term
    check(not imag, "a real trace was expected")
    return real


def contractions(singles, pairs, thirds):
    def v(i, a):
        return singles[bit_label((i,), (a,))]

    def t(i, j, a, b):
        return pairs[bit_label((i, j), (a, b))]

    def h(i, j, k, a, b, c):
        return thirds[bit_label((i, j, k), (a, b, c))]

    w = sum(
        t(i, j, a, b) * t(j, k, b, c) * t(k, i, c, a)
        for i, j, k in triples
        for a, b, c in product(axes, repeat=3)
    )
    z = -sum(
        sign[q] * prod(t(i, j, a, q[a]) for a in axes) for i, j in edges for q in perms
    )
    cross = replacement = internal = 0
    for i, j in edges:
        for a, b in product(axes, repeat=2):
            e = t(i, j, a, b)
            if not e:
                continue
            other = [k for k in sites if k != i and k != j]
            for k, c in product(other, axes):
                cross += e * v(k, c) * h(i, j, k, a, b, c)
                r, s = [u for u in axes if u != a]
                f, g = [u for u in axes if u != b]
                cofactor = h(i, j, k, r, f, c) * h(i, j, k, s, g, c) - h(
                    i, j, k, r, g, c
                ) * h(i, j, k, s, f, c)
                internal -= 2 * e * ((-1) ** (a + b)) * cofactor
            for k, l in combinations(other, 2):
                for c, d in product(axes, repeat=2):
                    replacement += 2 * e * h(i, k, l, a, c, d) * h(j, k, l, b, c, d)
    return w, z, cross, replacement, internal


def example(state):
    series = [{q: average(state, q) for q in support} for support in (S1, S2, S3)]
    a, b, g = [sum(x * x for x in row.values()) for row in series]
    w, z, u, r, s = contractions(*series)
    p, q, h = series
    check(multiply(q, q, q) == 6 * (w + z), "triangle and determinant")
    check(multiply(p, q, h) == u, "symmetrized product")
    check(multiply(q, h, h) == r + s, "replacement and cofactor terms")
    check(7 * u * u <= 15 * a * b * g, "cross bound")
    check((r + s) ** 2 <= 8 * b * g * g, "Jordan bound")
    check((8 * abs(w) + 6 * abs(z)) ** 2 <= 9 * b**3, "layer bound")
    return a, b, g, w, z, u, r, s


def main():
    check(tuple(map(len, (S1, S2, S3))) == (21, 189, 945), "sector sizes")
    pinned = example({0: (1, 0)})
    check(pinned == (7, 21, 35, 35, 0, 105, 420, 0), "product example")
    bell = example({0: (1, 0), 3: (1, 0)})
    check(bell[4] == 8 and bell[7] != 0, "Bell signs")
    steane = {
        sum(((j & x).bit_count() % 2) << (j - 1) for j in range(1, 8)): (1, 0)
        for x in range(8)
    }
    check(example(steane)[:3] == (0, 0, 448), "Steane word")
    state = {
        i: ((17 * i * i + 5 * i + 1) % 23 - 11, (i**3 + 3 * i) % 31 - 15)
        for i in range(128)
    }
    dense = example(state)
    check(all(dense), "dense complex example needs all terms")
    print("All contractions agree with Pauli traces on four exact inputs.")
    print("Product example", pinned)
    print("Complex example, unnormalized", dense)


if __name__ == "__main__":
    main()
