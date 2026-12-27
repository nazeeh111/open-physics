"""Independent verification using labelled slots of two matrix elements.

This file only reads the JSON. It constructs signed basis vectors, uses
permutations of the four slots, and tests the listed spin rows at site one.
Run with Python 3.10 or later.
"""
from fractions import Fraction
from math import factorial, isqrt
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import json

D = range(128)
J = range(7)
DIGITS = [tuple((x >> j) % 2 for j in J) for x in D]
POPCOUNT = tuple(map(sum, DIGITS))
ROOT = Path(__file__).resolve().parent.parent / "checks"
EXPECT = {
    'all': (103818605268477685299937280, 2854422462226753443, 167729),
    'spin': (74036331714916542389944320, 10661982348794485139, 119613),
    'five': (-351406102270750393936904192, None, -254000),
}


def test(condition, text):
    if not condition:
        raise ValueError(text)


@cache
def orbit(a, b, columns):
    # Positions are (row 1, row 2, column 1, column 2).
    # Exchange the two factors, take adjoints, and (only for rank one)
    # exchange column indices. Keep the least resulting word.
    names = []
    for i, j in ((0, 1), (1, 0)):
        for u, v in (((i, j), (j, i)) if a == b == 0 else ((i, j),)):
            order = (i, j, 2+u, 2+v)
            for perm in (order, order[2:] + order[:2]):
                code = tuple(sorted(tuple(c[t] for t in perm) for c in columns))
                names.append(((a, b)[i], (a, b)[j], code))
    return min(names)


@cache
def word(x, z, y, t):
    return tuple(sorted(zip(DIGITS[x], DIGITS[z], DIGITS[y], DIGITS[t])))


@cache
def spin(j, f, g):
    # Act on all seven factors with the real matrix sending 0 to 1
    # and 1 to -0. At j do Z^g before this and X^f after it.
    perm = []
    for bits in DIGITS:
        h = 0
        phase = 1
        for i, bit in enumerate(bits):
            if i == j and g and bit:
                phase *= -1
            if bit:
                phase *= -1
            h += ((1-bit) ^ (f if i == j else 0)) << i
        perm.append((h, phase))
    return perm


def expand(label, values):
    # Attach a coefficient to each pair of strings in the support.
    if label[0] == 'prod':
        _, flip, m, d, k, a, b = label
        test(type(flip) is bool and a in (0, 1) and b in (0, 1), 'factors')
    else:
        _, m, d, k = label
        flip = True
    test(min(m, d, k) >= 0 and m+d+2*k <= 7, 'region')
    vectors = []
    for item in values:
        if label[0] == 'vec':
            layer, part, coef = item
            test(part in (0, 1), 'component')
        else:
            layer, coef = item
            part = 0
        test(0 <= layer <= 7-m-d-2*k and type(coef) is int, 'coefficient')
        for p in product((0, 1), repeat=k):
            head = [b for bit in p for b in (bit, 1-bit)]
            for tail in product((0, 1), repeat=7-m-d-2*k):
                if sum(tail) != layer:
                    continue
                free = head + list(tail)
                common = [1]*m + [0]*d
                x = sum(t << j for j, t in enumerate(common + free))
                other = common + [1-t for t in free]
                z = sum((t ^ flip) << j for j, t in enumerate(other))
                vectors.append((part, x, z, coef * (-1)**sum(p)))
    return vectors


step = Fraction(1, 31250)
roots = [
    [Fraction(36, 100), 0, 2*step, 4*step, 1, 4*step, 2*step, 4*step/3],
    [0, step*17/4] + [Fraction(n, 100) for n in (90, 150, 110, 75, 51, 36)],
]


def orbit_limit(key):
    a, b, cols = key
    w = list(map(sum, zip(*cols)))
    numerator = roots[a][w[0]] * roots[b][w[1]] * roots[a][w[2]] * roots[b][w[3]]

    def count(i, j):
        sizes = [0]*4
        for row in cols:
            sizes[2*row[i]+row[j]] += 1
        n = factorial(7)
        for d in sizes:
            n //= factorial(d)
        return n

    d = max(count(0, i)*count(j, k) for i, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2)))
    return min(Fraction(1), Fraction(numerator, isqrt(d)))


def verify(mode):
    data = json.loads((ROOT / (mode + '.json')).read_bytes())
    denom = 2**(90 if mode == 'five' else 89)
    test(data['condition'] == mode and data['scale'] == denom, 'mode/scale')
    target, budget, limit = EXPECT[mode]
    test(data['upper'] == target, 'constant')
    totals = defaultdict(int)
    ok = [set(x for x in D if POPCOUNT[x] != 1), set(range(1, 128))]
    penalty = Fraction(0)

    def collect(w, a, x, y, b, z, t):
        if x not in ok[a] or y not in ok[a] or z not in ok[b] or t not in ok[b]:
            return
        # Base-three charges test the seven local phase integrals.
        if charges[x] + charges[z] != charges[y] + charges[t]:
            return
        totals[orbit(a, b, word(x, z, y, t))] += w

    charges = [sum(3**j * t for j, t in enumerate(r)) for r in DIGITS]
    for x, y in product(ok[0], repeat=2):
        collect(-target, 0, x, x, 0, y, y)
    if mode == 'five':
        for a in ok[0]:
            for b in ok[1]:
                if POPCOUNT[b] == 5:
                    collect(-denom, 0, a, a, 1, b, b)
    else:
        for y in ok[0]:
            collect(2**89, 0, y, y, 0, 0, 0)

    for tag, w in data['identities']:
        if tag[0] in ('diag', 'comp'):
            test(mode == 'five' and type(w) is int, 'near equality')
            if tag[0] == 'diag':
                _, a, x = tag
                test(a in (0, 1), 'trace')
            else:
                _, x = tag
                a = 1
            test(x in D, 'index')
            factor = (2 if tag[0] == 'diag' else 1)
            mass = min(a+1, roots[a][POPCOUNT[x]]**2)
            penalty += abs(w)*factor*mass*20*step/POPCOUNT.count(POPCOUNT[x])
            for y in ok[1]:
                if POPCOUNT[y] in (2, 6):
                    u = w*(POPCOUNT[y]-3)
                    if tag[0] == 'diag':
                        collect(u, a, x, x, 1, y, y)
                    else:
                        collect(u, 1, y, x, 1, x, y)
            continue
        kind, a, b, *args = tag
        test(a in (0, 1) and b in (0, 1) and type(w) is int, 'identity')
        if kind == 'spin':
            f, g, x = args
            test(mode == 'spin' or (mode == 'five' and f == g == 0), 'spin scope')
            test(f in (0, 1) and g in (0, 1) and x in D, 'spin label')
            perm = spin(0, f, g)
            for y, (t, s) in enumerate(perm):
                collect(-w*s, a, x, y, b, perm[x][0], t)
            continue
        m, i, j, x, z = args
        size = 2**m
        test(kind in ('kl', 'm') and m in (0, 1, 2) and x in D and z in D
             and i in range(size) and j in range(size), 'matrix unit')
        if kind == 'm' and mode != 'all' and i == j:
            for y in ok[0]:
                collect(w*(1+a), b, x, z, 0, y, y)
        for row in D:
            if row % size != i:
                continue
            col = row - i + j
            if kind == 'kl':
                collect(-w, b, col, z, a, x, row)
                if a == b:
                    collect(w, a, x, z, 0, col, row)
            elif mode == 'all':
                collect(w*(1+a), b, x, z, 0, col, row)
                collect(-w, b, x, z, a, col, row)
            else:
                collect(-size*w, b, x, z, a, col, row)

    for tag, values, w in data['positive']:
        test(type(w) is int and w >= 0, 'multiplier')
        kind = tag[0]
        if kind == 'trace1' or kind == 'max':
            _, a, i, *rest = tag
            test(not values and a in (0, 1) and i in range(8), 'scalar test')
            x = max(u for u in D if POPCOUNT[u] == i)
            if kind == 'trace1':
                test(not rest, 'trace label')
                collect(2*w, a, x, x, 0, 0, 0)
                for z in D:
                    if POPCOUNT[z] == 1:
                        collect(-w, a, x, x, 1, z, z)
            else:
                j, r = rest
                z = min(u for u in D if POPCOUNT[u] == j and POPCOUNT[u & x] == r)
                collect(w, a, x, x, 0, 0, 0)
                for b in (0, 1):
                    collect(-w, b, z, z, a, x, x)
            continue
        test(kind in ('prod', 'vec', 'red'), 'matrix test')
        terms = expand(tag, values)
        for (a, x, z, u), (b, y, t, v) in product(terms, repeat=2):
            c = w*u*v
            if kind == 'vec':
                collect(c, b, t, y, a, x, z)
            if kind == 'red':
                collect(-c, 1, x, z, 1, t, y)
                collect(2*c, 1, x, y, 1, t, z)
            if kind == 'prod':
                if tag[1]:
                    collect(c, tag[-2], x, y, tag[-1], t, z)
                else:
                    collect(c, tag[-2], x, y, tag[-1], z, t)
    loss = sum(abs(w)*(orbit_limit(k) if mode == 'five' else 1) for k, w in totals.items())
    print(mode, 'orbits', len(totals), 'loss', loss, 'penalty', penalty, 'numerator', target+loss+penalty,
          flush=True)
    if mode == 'five':
        test(max(loss/26920, penalty/2338)*10**6 < denom, 'error estimates')
    else:
        test(loss == budget, 'coefficient sum')
    test((target+loss+penalty)*10**6 < limit*denom, 'bound')


if __name__ == '__main__':
    for case in EXPECT:
        verify(case)
