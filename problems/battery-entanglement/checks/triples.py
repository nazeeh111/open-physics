"""Exact checks of the three-replica battery plus a physical-space transition.

Run python3 -B checks/triples.py with NumPy 2.0 or newer.
"""

from itertools import combinations
from math import sqrt

import numpy as np


def require(predicate, label):
    if not predicate:
        raise AssertionError(label)


def design(n):
    q = 2 * n + 1
    triples = [(3 * x, 3 * x + 1, 3 * x + 2) for x in range(q)]
    for x, y in combinations(range(q), 2):
        z = (x + y) * (n + 1) % q
        for a in range(3):
            triples.append((3 * x + a, 3 * y + a, 3 * z + (a + 1) % 3))
    return triples


# Binary Pauli masks are ordered (X, Z). All individual strings below have
# the usual Hermitian convention, i.e. each overlapping bit is Y.
def parity(p, q):
    return ((p[0] & q[1]) ^ (p[1] & q[0])).bit_count() & 1


def line(first, t, a):
    mask = sum(
        1 << (first + 3 * r + c)
        for r in range(3)
        for c in range(3)
        if (r, c, (c - r) % 3)[t] == a
    )
    return (mask if t != 1 else 0, mask if t != 0 else 0)


def product(p, q):
    return (p[0] ^ q[0], p[1] ^ q[1])


def local_code():
    generators = [
        product(line(0, t, 0), line(0, t, a)) for t in range(3) for a in (1, 2)
    ]
    span = {(0, 0)}
    for p in generators:
        require(all(not parity(p, q) for q in generators), "stabilizer commutation")
        require(
            all(not parity(p, line(0, t, a)) for t in range(3) for a in range(3)),
            "line preserves code",
        )
        span |= {product(p, q) for q in span}
    require(len(span) == 64, "independent stabilizers")
    # A diagonal chosen to be a row instead would produce three or zero
    # crossings with that row, failing the required one-crossing check.
    require(not parity(line(0, 0, 0), (line(0, 0, 1)[0],) * 2), "wrong slope control")
    return generators


def physical_terms(n):
    m = 6 * n + 3
    triples = design(n)
    require(len(triples) == m * (m - 1) // 6, "triple count")
    pairs = {tuple(sorted(pair)) for t in triples for pair in combinations(t, 2)}
    require(pairs == set(combinations(range(m), 2)), "unique pair cover")
    terms = [[(1 << i, 0) for _ in range(3)] for i in range(m)]
    for j, triple in enumerate(triples):
        for t, i in enumerate(triple):
            for a in range(3):
                terms[i][a] = product(terms[i][a], line(m + 9 * j, t, a))
    total = m + 9 * len(triples)
    loads = [0] * total
    for i, star in enumerate(terms):
        for p in star:
            support = p[0] | p[1]
            require(support.bit_count() == 9 * n + 4, "term support")
            require(support & ((1 << m) - 1) == 1 << i, "private site")
            while support:
                low = support & -support
                loads[low.bit_length() - 1] += 1
                support ^= low
            for j in range(i + 1):
                for q in terms[j]:
                    require(parity(p, q) == (i != j), "star commutation")
                    if i != j:
                        require(
                            ((p[0] | p[1]) & (q[0] | q[1])).bit_count() == 1,
                            "crossing count",
                        )
    require(set(loads) == {3}, "supplied decomposition load")
    return terms


def full_space(terms, stabilizers):
    # n=0 has three private qubits, nine grid qubits and one auxiliary.
    # Evaluate all 8192 computational amplitudes. No code compression.
    states = np.arange(1 << 13, dtype=np.int64)

    def action(p, psi):
        x, z = p
        phase = (1j) ** ((x & z).bit_count() % 4)
        signs = 1 - 2 * (np.bitwise_count(states & z).astype(int) & 1)
        return phase * (signs * psi)[states ^ x]

    def norm(psi):
        return np.linalg.norm(psi)

    def close(a, b, label):
        require(norm(a - b) < 2e-10, label)

    def h(psi):
        return sum(action(p, psi) for r in terms for p in r) / 3

    aux = [(1 << 12, 0), (1 << 12, 1 << 12), (0, 1 << 12)]
    charge = [product((0, 1 << i), p) for i, p in enumerate(aux)]

    def c(psi):
        return sum(action(p, psi) for p in charge)

    # i X Z = Y on the private site. Star and auxiliary are disjoint.
    bs = [product(terms[i][0], p) for i, p in enumerate(charge)]
    rng = np.random.default_rng(12282026)
    psi = rng.normal(size=len(states)) + 1j * rng.normal(size=len(states))
    close(c(c(psi)), 3 * psi, "global charger square")
    for x, z in stabilizers:
        psi += action((x << 3, z << 3), psi)
    for p in bs:
        psi += action(p, psi)
    require(norm(psi) > 1e-4, "nonempty code")
    v = psi / norm(psi)
    for p in bs:
        close(action(p, v), v, "joint plus sector")
    for star in terms:
        for p in star[1:]:
            close(action(p, v), action(star[0], v), "replica equality")
    u = (v - h(v) / sqrt(3)) / sqrt(2)
    close(norm(u), 1, "ground norm")
    close(h(u), -sqrt(3) * u, "ground eigenvalue")
    close(h(c(u)), sqrt(3) * c(u), "upper transition")
    close(1j * (h(c(u)) - c(h(u))), 2 * sum(action(p, u) for p in bs), "commutator")
    red = u.reshape(2, -1) @ u.reshape(2, -1).conj().T
    close(red, np.eye(2) / 2, "initial entropy")
    evolved = (u - 1j * c(u) / sqrt(3)) / sqrt(2)
    power = np.vdot(evolved, 1j * (c(h(evolved)) - h(c(evolved))))
    close(power, 6, "peak in original units")
    reverse = (u + 1j * c(u) / sqrt(3)) / sqrt(2)
    close(np.vdot(reverse, 1j * (c(h(reverse)) - h(c(reverse)))), -6, "reverse control")


if __name__ == "__main__":
    stabilizers = local_code()
    for n in range(13):
        terms = physical_terms(n)
        if not n:
            full_space(terms, stabilizers)
    print("OK. Triple designs, loads, supports and Pauli relations for n=0,...,12.")
    print("OK. Full 13-qubit test at n=0, peak 6, g=1, k=4, initial entropy ln 2.")
