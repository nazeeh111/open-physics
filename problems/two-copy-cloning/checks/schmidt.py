#!/usr/bin/env python3
"""Exact verification for the two-copy Schmidt spectrum inequalities.

Requires only the Python standard library. Each factor in the file is an
integer row. The proof uses its outer product divided by scale squared.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
import gzip
import json
import sys

G = range(4)
signs = (1, -1)
labels = tuple(product(G, signs))


def chi(i, j):
    return 1 if not i or not j or i == j else -1


def address(p, k, t, i, j):
    return 128*p + 32*k + 16*(t == -1) + 4*i + j


def decode(x):
    return x//128, x//32 % 4, (-1)**(x//16 % 2), x//4 % 4, x % 4


def transforms(mirror):
    for tail, u, v, s, swap, adj in product(
            permutations((1, 2, 3)), G, G, signs, range(2), range(2 if mirror else 1)):
        g = (0, *tail)
        perm = []
        for raw in range(256):
            p, k, t, i, j = decode(raw)
            if adj:
                i, j = j, i
            if p == 0:
                a, b, r = g[k] ^ v, t*s*chi(u, g[k] ^ v), u
            else:
                a, b, r = g[k] ^ u, t*s*chi(g[k], v), v
            perm.append(address(p ^ swap, a, b, g[i] ^ r, g[j] ^ r))
        assert len(set(perm)) == 256
        yield perm


@lru_cache(None)
def orbits(mirror=True):
    maps = list(transforms(mirror))
    bins = [[-1]*256 for _ in range(256)]
    n = 0
    for i in range(256):
        for j in range(i + 1):
            if bins[i][j] >= 0:
                continue
            for m in maps:
                a, b = m[i], m[j]
                assert bins[a][b] in (-1, n)
                bins[a][b] = bins[b][a] = n
            n += 1
    assert n == (90 if mirror else 128) and min(map(min, bins)) == 0
    if not mirror:
        return [[v+90 for v in row] for row in bins]
    return bins


def diagonal(p, i):
    return tuple(address(p, k, t, i, i) for k, t in labels)


@lru_cache(None)
def elimination(lift):
    """Differences of two diagonal sums, tested against one block."""
    bins = orbits()
    base = diagonal(0, 0)
    pivots = {}
    tables = [bins, orbits(False)] if lift else [bins]
    for ref, p, i, y in product(tables, range(2), G, range(256)):
        row = Counter(ref[y][z] for z in diagonal(p, i))
        row.subtract(bins[y][z] for z in base)
        work = {j: Fraction(c) for j, c in row.items() if c}
        while work:
            j = min(work)
            c = work[j]
            if j not in pivots:
                pivots[j] = {a: b/c for a, b in work.items()}
                break
            for a, b in pivots[j].items():
                r = work.get(a, 0) - c*b
                if r:
                    work[a] = r
                else:
                    del work[a]
    assert len(pivots) == (17 if lift else 7)
    return pivots


def square(rows, n):
    assert rows and all(len(r) == n and all(type(x) is int for x in r)
                        for r in rows)
    gram = [[0]*n for _ in range(n)]
    for row in rows:
        active = [(i, a) for i, a in enumerate(row) if a]
        for i, a in active:
            v = gram[i]
            for j, b in active:
                v[j] += a*b
    return gram


def verify(blob):
    c = json.loads(gzip.decompress(blob))
    s = Fraction(*c.pop('s'))
    kappa = Fraction(*c.pop('k'))
    upper = Fraction(c.pop('u'), 10**8)
    scale = c.pop('scale')
    assert s > 1 and kappa >= 1 and type(scale) is int and scale > 0
    gamma, delta = 4/(s-1), 8/(s*s-1)
    index = orbits()
    coeff = Counter()
    for i, j in product(diagonal(0, 0), repeat=2):
        coeff[index[i][j]] -= upper

    # Direct expansion of all label pairs, with no symmetry factor.
    for (k, t), (l, u) in product(labels, repeat=2):
        q = t*u*chi(k, l)

        def at(i, j, h, r):
            return index[address(0, k, t, i, h)][address(1, l, u, j, r)]

        for i, j in product(G, repeat=2):
            coeff[at(i, j, i, j)] += Fraction(q*chi(i ^ l, j ^ k), 4)
            if q == 1:
                coeff[at(i, k, j, k)] += (2*gamma-delta)/16
                coeff[at(l, i, l, j)] += (2*gamma-delta)/16
                coeff[at(i, k, l, j)] += delta/8

    squares = Counter()
    global_gram = square(c.pop('g'), 256)
    for i in range(256):
        for j in range(256):
            squares[index[i][j]] += global_gram[i][j]
    for p, k, t in [(0, 0, 1), (0, 0, -1), (0, 1, 1),
                    (1, 0, 1), (1, 0, -1)]:
        block = square(c.pop(f'p0,0,1,{p},{k},{t}'), 16)
        for i, j, h, r in product(G, repeat=4):
            x, y = address(0, 0, 1, i, h), address(p, k, t, j, r)
            squares[index[x][y]] += block[4*i+j][4*h+r]
    # The stronger variant retains the second moment matrix H.
    lift = 'a' in c
    assert (scale, lift) in ((10**12, False), (10**14, True))
    if lift:
        second = orbits(False)
        rate = kappa + 1/kappa
        aux = square(c.pop('a'), 256)
        plus = square(c.pop('r'), 256)
        minus = square(c.pop('l'), 256)
        adj = []
        for i in range(256):
            party, k, t, j, h = decode(i)
            adj.append(address(party, k, t, h, j))
        for i in range(256):
            for j in range(256):
                other = adj[j]
                squares[index[i][j]] += rate * aux[i][j]
                squares[index[i][other]] += plus[i][j] - minus[i][j]
                squares[second[i][j]] += plus[i][j] + minus[i][j] - aux[i][j]
                squares[second[adj[i]][other]] -= aux[i][j]
        factor = 1
    else:
        second = index
        factor = kappa
    # The slice uses sign before label. The full Gram uses label before sign.
    labels_by_index = tuple((a % 4, (-1)**(a//4)) for a in range(8))
    test = square(c.pop('slice'), 32)
    assert not c
    for a, b, i, j in product(range(8), range(8), G, G):
        value = test[4*a+i][4*b+j]
        ka, ta = labels_by_index[a]
        kb, tb = labels_by_index[b]
        x, y = address(0, ka, ta, 0, i), address(0, kb, tb, 0, j)
        squares[second[x][y]] -= value
        if a == b:
            h = address(0, ka, ta, i, j)
            for z in diagonal(0, 0):
                squares[index[h][z]] += factor*value
    for j, a in squares.items():
        coeff[j] += Fraction(a, scale**2)
    for j, row in sorted(elimination(lift).items()):
        a = coeff[j]
        for k, b in row.items():
            coeff[k] -= a*b
        assert not coeff[j]
    # Every averaged inner product has absolute value at most one.
    error = sum(map(abs, coeff.values()))
    assert upper + error < s, (upper, error, s)
    print('s', s, 'ratio', kappa, 'centre', upper, 'error', error)
    print('threshold', (4+s)/16, 'sha256', sha256(blob).hexdigest())
    return s, kappa, upper, error, lift


REFERENCES = (
    ('equal', '2592deeaaec1e1c6fa1f88ae6fc9911ed09fb19a09da8ecca7bb4b8f50daf573',
     Fraction(2597, 500), Fraction(1), Fraction(519282462, 10**8),
     Fraction(80, 10**5), False),
    ('spread', 'ebcbc0e5adc8f86c05994fc4972f58ae18160d94b4a066b11ddb419124bdace9',
     Fraction(3248, 625), Fraction(28, 25), Fraction(519662853, 10**8),
     Fraction(1, 10**8), True),
)


def main():
    if not __debug__:
        raise SystemExit('Enable Python assertions for this verification.')
    if len(sys.argv) > 1:
        for name in sys.argv[1:]:
            verify(Path(name).read_bytes())
        return
    for name, digest, target, ratio, centre, tolerance, lifted in REFERENCES:
        blob = Path(__file__).with_name(name+'.json.gz').read_bytes()
        assert sha256(blob).hexdigest() == digest
        s, kappa, upper, error, lift = verify(blob)
        assert (s, kappa, upper, lift) == (target, ratio, centre, lifted)
        assert error < tolerance and centre + tolerance < target
        assert 5 < target and target**3-2*target**2-17*target+2 < 0
    print('Both Schmidt spectrum certificates verified.')


if __name__ == '__main__':
    main()
