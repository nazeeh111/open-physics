#!/usr/bin/env python3
"""Integer correction on the 445 largest nonconstant coefficients."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import gzip
import json

HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / 'ledger.py'))
CHECK = BASE['CHECK']
V = BASE['WORDS']
PHASE = run_path(str(HERE.parents[1] / 'checks/variational_direct.py'))
SHA = '0de9aeb87835dd24dd543283511f496573c69dfbb3d799d526fffc055cc12e7a'
K = 1253 * 10**21
INCREMENTS = (4308704924462141539342933, 4102531562350410729459172)
CLASSES = {
    (0, 0): 182817191578466836308,
    (0, 3): 33501454219274506623378,
    (1, 1): 293232036645454278780,
    (1, 2): 322069241675223973164,
    (0, 1): 287055098881635452318456,
}
FLOOR = F(519825, 100000)
SHARE = F(28105, 100000)
COST_MIN = 153*10**20
ENDPOINT = (137973762627726434644502246986961, 30)
MIXED = (78185299226726973761586893027752, 17)
RESULT = F(23455574688169176559657078543720157483,
           40799997503040000000000000000000000000)


def read():
    raw = (HERE / 'correction.json.gz').read_bytes()
    CHECK(BASE['digest'](raw) == SHA, 'correction digest')
    rows, factor, k = json.loads(gzip.decompress(raw))
    CHECK(V['integer'](k) == K, 'empty-word coefficient')
    vs = [V['checked_row'](r) for r in rows]
    CHECK(len(vs) == len(factor) == 227, 'row count')
    CHECK(all(len(a)+len(b) <= 2 for x, a, b in vs), 'correction words')
    CHECK(all(len(f) == 54 and all(type(x) is int for x in f) for f in factor),
          'correction factor')
    return vs, factor


def raw_entry(u, v):
    """Build a Pauli product in physical order, including referee phases."""
    x, a, b = u
    y, c, d = v

    def phase(i, j):
        return PHASE['e1'](i//4, j//4) + PHASE['e1'](i%4, j%4)

    ref = h = 0
    left, right = [], []
    for w, side in [(b[::-1], right), (a[::-1], left), (c, left), (d, right)]:
        for k in w:
            p = k % 16
            h -= phase(ref, p)
            ref ^= p
            if side and side[-1]//16 == k//16:
                q = side.pop() % 16
                h += phase(q, p)
                if q != p:
                    side.append(k-p+(p^q))
            else:
                side.append(k)
    for side in (right, left):
        if side and side[0]//16 == x:
            p = side.pop(0) % 16
            h -= phase(p, ref)
            ref ^= p
    for side in (left, right):
        if side and side[-1]//16 == y:
            p = side.pop() % 16
            h -= phase(ref, p)
            ref ^= p
    if x == y and ((not left and ref & [15, 12, 3, 0][x])
                   or (not right and ref & [0, 3, 12, 15][x])):
        return None, 0
    tag, p = PHASE['key'](x, y, tuple(left), tuple(right))
    if p is None:
        return None, 0
    CHECK((h-p) % 2 == 0, 'Pauli phase')
    return tag, 1-(h-p) % 4


def inner(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def gram(rows, factor, direct):
    out = Counter()
    entry = raw_entry if direct else V['entry']
    for i, u in enumerate(rows):
        for j in (range(len(rows)) if direct else range(i+1)):
            tag, sign = entry(u, rows[j])
            if sign:
                out[tag] += sign * (1 if direct or i == j else 2) * inner(factor[i], factor[j])
    return out


def correction(large, small, second=True):
    rows, factor = read()
    out = gram(rows, factor, False)
    if second:
        CHECK(out == gram(rows, factor, True), 'ordinary and physical products disagree')
    CHECK(len(out) == 4246, 'correction support')
    # This is addition of a square. Counter.update preserves negative values.
    out.update(large)
    for i, j, v in [(0, 1, 4), (0, 3, 1), (1, 2, 1)]:
        out[i, j, (), ()] -= v*K
    diag = tuple(out.pop((i, i, (), ())) for i in (0, 1))
    rem = Counter(small)
    for tag, z in out.items():
        rem[tag[:2]] += abs(z)
    CHECK(diag == INCREMENTS and rem == CLASSES, 'corrected totals')
    print('Added diagonals', *diag, flush=True)
    print('Class bounds', [int(rem[k]) for k in CLASSES], flush=True)
    return diag, rem


def projection(doc):
    """Reconstruct all twenty mixed rows at mask zero before projecting."""
    _, _, gates, labels, factor = next(b for b in doc["joint"] if b[:2] == [0, 'skew'])
    inputs = [(v, f) for v, f in zip(labels, factor[len(gates):], strict=True)
              if v[0] in (1, 2)]
    CHECK(len(inputs) == 20, 'mixed rows')

    def take(k):
        row, = (v for h, v in inputs if h == k)
        CHECK(len(row) == 76 and all(type(i) is int for i in row), 'row length')
        return row

    C, L, M, Z = [], [], [], []
    for x, a, b in [(1, 4, 1), (2, 1, 4)]:
        plain = [take([x, j, [], []]) for j in range(4)]
        letters = [take([x, x, [a*j], []]) for j in (1, 2, 3)]
        letters += [take([x, x, [], [48+b*j]]) for j in (1, 2, 3)]
        C.extend(plain[x])
        L.extend(plain[3-x])
        M.extend(i+j-2*k for i, j, k in zip(plain[0], plain[3], plain[3-x], strict=True))
        Z.extend(map(sum, zip(*letters, strict=True)))
    # The integer vector W is 2500 times the unprojected expression.
    W = [2500*c + 3249*l + 1020*m for c, l, m in zip(C, L, M, strict=True)]
    d, k = inner(Z, Z), inner(W, Z)
    projected = [d*w-k*z for w, z in zip(W, Z, strict=True)]
    CHECK(d > 0 and inner(projected, Z) == 0, 'fourth vector')
    CHECK(inner(projected, L) < 0 < inner(projected, M), 'gradient signs')
    margin = inner(projected, W) - 4*2500**2*d*COST_MIN
    CHECK(margin > 0, 'input lower bound')
    print('Projection data', d, inner(projected, L), inner(projected, M), margin, flush=True)
    return COST_MIN


def final(diag, increments, rem, fees, lower):
    q = F(887, 1000)
    v = (q/2 + F(1, 8)) / (q*q-F(1, 4))
    y = SHARE
    x = F(1, 2)-y
    CHECK(FLOOR > 4*q and v/(FLOOR-4*q+2*v) < y, 'mixed share')
    CHECK((FLOOR-1)*x/(8*y) > F(51, 125), 'mixed overlap')
    # The first comparison uses the new uncorrected sums alone.
    first = BASE['CORE']['mass_upper'](*diag, sum(BASE['RESIDUAL'].values()), BASE['D'])
    ell = F(3249, 2500)
    CHECK(first == F(9198291602438321696399984730561,
                     16000000000000000000000000000000), 'first bound')
    CHECK(4*first-1 < ell and 4*first < BASE['B'], 'slope and overlap')
    a = diag[0] + increments[0] - fees[0] + rem[0, 0] + F(rem[0, 3], 4)
    b = diag[1] + increments[1] - fees[1] + rem[1, 1] + F(rem[1, 2], 2)
    a += F(17*rem[0, 1], 60)
    b += F(15*rem[0, 1], 68)
    CHECK(a == F(*ENDPOINT) and b == F(*MIXED) and a < b, 'prices or order')
    CHECK(0 <= lower and 4*lower < BASE['D']**2, 'denominator')
    numerator = x*a+y*b+K*ell/2-4*BASE['B']*lower
    result = numerator/(4*(BASE['D']**2-4*lower))
    CHECK((4+FLOOR)/16 < result == RESULT < F(574891572, 10**9), 'final comparison')
    print('Extended upper bound', result, flush=True)
    return result


if __name__ == '__main__':
    doc = BASE['read_source']()
    inc, remainder = correction(BASE['read_large'](), BASE['TAIL'])
    fees = run_path(str(HERE / 'debits.py'))['FEES']
    final(BASE['DIAG'], inc, remainder, fees, projection(doc))
