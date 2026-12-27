"""Independent interpolation on two phases.

An amplitude is an integer times a power of i times a positive square
root. Evaluate at 1, i, -1. After clearing the two Laurent denominators,
the tested polynomials have degree at most two in each variable.
"""
from collections import Counter
from itertools import combinations, product

OUTER = tuple(range(6))
SITES = OUTER + (6,)
PAIRS = tuple(combinations(SITES, 2))


def test(ok):
    if not ok:
        raise ArithmeticError('grid identity')


def amplitude(zeros, u, v):
    z = tuple(sorted(zeros))
    if len(z) == 7:
        return (2, 0, 6)
    if len(z) != 3:
        return (0, 0, 1)
    if z[-1] == 6:
        return (2, 0, 1) if z[0] // 2 != z[1] // 2 else (2, 1, 2)
    if len(set(i // 2 for i in z)) == 3:
        return ((-1)**sum(z), v, 6)
    b = next(i for i in z if (i ^ 1) not in z)
    a = next(i for i in z if i != b)
    return (2 if b // 2 == (a // 2 + 1) % 3 else -2, u, 1)


def expand(seq, conjugate=False):
    terms = Counter()
    for (c, i, j), (d, k, l) in seq:
        if not c*d:
            continue
        a = (i + (-k if conjugate else k)) % 4
        t, m = j*l, 1
        for p in (2, 3):
            if t % (p*p) == 0:
                t //= p*p
                m *= p
        terms[a % 2, t] += (-1)**(a//2) * c*d*m
    return {s: q for s, q in terms.items() if q}


def grid(u, v):
    samples = 0
    for p in PAIRS:
        group = [[] for _ in range(4)]
        for rest in product((0, 1), repeat=5):
            for a, r in enumerate(product((0, 1), repeat=2)):
                it = iter(rest)
                z = [i for i in SITES if (r[p.index(i)] if i in p else next(it)) == 0]
                group[a].append(amplitude(z, u, v))
        for i, j in product(range(4), repeat=2):
            test(expand(zip(group[i], group[j]), True) == ({(0, 1): 48} if i == j else {}))
            samples += 1
    # Differentiate one triple, hold two sites fixed, and fill the remaining
    # three positions with a second triple.
    full = set(SITES)
    pos = {t: amplitude(t, u, v) for t in combinations(SITES, 3)}
    matrix = {}
    for p in PAIRS:
        null = Counter()
        for i in SITES:
            sequence = []
            for t, val in pos.items():
                if i not in t:
                    continue
                r = set(t) - {i}
                if r & set(p):
                    continue
                sequence.append((val, pos[tuple(sorted(full - r - set(p)))]))
            matrix[p, i] = expand(sequence)
            if i in OUTER:
                null.update(matrix[p, i])
        test(all(q == 0 for q in null.values()))
    for i, j in product(OUTER, SITES):
        expected = 0
        if i == j:
            expected = -24*((-1)**u+(-1)**v)
        elif i ^ j == 1:
            expected = -8*(-1)**u + 24*(-1)**v
        elif j != 6:
            expected = 8*(-1)**u
        test(matrix[(i, 6), j] == ({(0, 1): expected} if expected else {}))
    test(matrix[(0, 2), 6] == {(0, 1): 16, (1, 2): 8})
    return samples


if __name__ == '__main__':
    checks = [grid(i, j) for i, j in product(range(3), repeat=2)]
    print('interpolation passed', sum(checks), 'pair entries and', 9*21, 'kernel rows')
