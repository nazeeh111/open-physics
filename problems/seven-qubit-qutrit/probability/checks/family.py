"""Verify a family over Z[r,s,X,X^-1,Y,Y^-1], r=i sqrt(2), s=sqrt(6)."""
from collections import Counter
from itertools import combinations, product

BITS = tuple(1 << i for i in range(7))
CENTER = BITS[-1]
PAIRS = tuple(i | j for i, j in combinations(BITS, 2))
TRIPLES = tuple(i | j | k for i, j, k in combinations(BITS, 3))


def require(ok, text):
    if not ok:
        raise ValueError(text)


def term(n, r=0, s=0, x=0, y=0):
    return {(r, s, x, y): n} if n else {}


def plus(*terms):
    p = Counter()
    for t in terms:
        p.update(t)
    return {i: v for i, v in p.items() if v}


def times(p, q):
    z = Counter()
    for (a, b, c, d), h in p.items():
        for (i, j, k, l), t in q.items():
            z[a ^ i, b ^ j, c+k, d+l] += h*t*(-2 if a & i else 1)*(6 if b & j else 1)
    return {i: v for i, v in z.items() if v}


def bar(p):
    return {(a, b, -x, -y): (-1)**a * t for (a, b, x, y), t in p.items()}


def family():
    pairs = [3, 12, 48]

    def value(t):
        counts = [(t & p).bit_count() for p in pairs]
        if t & CENTER:
            return term(2, r=int(2 in counts))
        if 2 in counts:
            a, b = counts.index(2), counts.index(1)
            return term(2 if (b-a) % 3 == 1 else -2, x=1)
        return term((-1)**((t & 42).bit_count()), s=1, y=1)

    return {t: value(t) for t in TRIPLES}


def check(c):
    # Scaled shell entries are indexed by their three zero positions.
    for p in PAIRS:
        total = plus(*(times(w, bar(w)) for t, w in c.items() if t & p == p))
        require(total == term(24), 'pair sum')
    x = {127 ^ t: v for t, v in c.items()}
    x[0] = term(2, s=1)
    require(len(x) == 36 and all(x.values()), 'support')
    n = 0
    for f, g in product(range(128), repeat=2):
        if (f | g).bit_count() > 2:
            continue
        # X^f Z^g suffices up to a scalar phase.
        overlap = plus(*(times(times(u, bar(x.get(t ^ f, {}))),
                              term((-1)**((g & t).bit_count()))) for t, u in x.items()))
        require(overlap == term(192 if not (f | g) else 0), ('Pauli', f, g))
        n += 1
    require(n == 211, 'number of tests')
    # Evaluate K(b) H(b)^T. Incompatible terms have no triple key.
    m = {(p, i): plus(*(times(c.get(127 ^ (p | q), {}), c.get(i | q, {}))
                        for q in PAIRS)) for i in BITS for p in PAIRS}
    for p in PAIRS:
        require(not plus(*(m[p, i] for i in BITS[:-1])), 'null vector')
    for a, b in product(range(6), range(7)):
        if a == b:
            val = plus(term(-24, x=2), term(-24, y=2))
        elif a ^ b == 1:
            val = plus(term(-8, x=2), term(24, y=2))
        elif b != 6:
            val = term(8, x=2)
        else:
            val = {}
        require(m[(1 << a) | CENTER, 1 << b] == val, 'six rows')
    require(m[5, CENTER] == plus(term(8, r=1), term(16)), 'center column')
    return n


if __name__ == '__main__':
    print('Laurent family passed', check(family()), 'self-tests and rank identities')
