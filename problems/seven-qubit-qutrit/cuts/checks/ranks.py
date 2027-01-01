"""The finite part of the cut theorem, by fraction-free integer elimination.

Site 1 of each block is its least significant bit. A uses the high
three bits of a mask, B the low four. The vacuum is mask 0.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def state(*indices):
    return {i: 1 for i in indices}


def vacuum(c):
    return {0: c} if c else {}


def cases():
    lines = {
        **{'T'+str(k): state(7, *[1 << j for j in range(k)]) for k in range(4)},
        'D': state(3, 5, 6), 'P': state(3, 5), 'R': state(3, 5, 4),
        'M': state(3, 4), 'W': state(1, 2, 4), 'd': state(3), 'w': state(1, 2),
    }
    reduced = {k: v for k, v in lines.items() if k != 'T3'}
    active = ['T0', 'T1', 'D', 'P', 'R', 'M', 'W']
    for a, b in combinations_with_replacement(active, 2):
        for c in (0, 1):
            yield ('F', a, b, c), lines[a], lines[b] | vacuum(c)
    for j in range(4):
        h = state(15, *(3, 5, 6)[:j])
        for a, g in reduced.items():
            for c in (0, 1):
                yield ('Q', a, j, c), g, h | vacuum(c)
        yield ('Q', 'T*', j, 2), (lines['T3'] | {1: -1}), h | vacuum(2)
    for a in ('d', 'T0', 'T1', 'P', 'D', 'D+'):
        g = state(3, 5, 6, 7) if a == 'D+' else lines[a]
        for b in (0, 1):
            yield ('C', a, b, 0), g, state(13, 14, *(1, 2)[:2*b])
    for a, g in reduced.items():
        for j, c in product(range(3), range(2)):
            h = state(13, 14, *(4, 8)[:j])
            yield ('E', a, j, c), g, h | vacuum(c)
        for j, h in enumerate([state(3, 4, 8), state(3, 5, 8), state(3, 5, 8, 2)]):
            yield ('I', a, j, 0), g, h
        if a not in ('W', 'w'):
            for b, c in product(range(2), repeat=2):
                yield ('S', a, b, c), g, state(3, 5, 9, *(2,)[:b]) | vacuum(c)
    for a, g in lines.items():
        yield ('L', a, 0, 0), g, state(1, 2, 4, 8)


def masks():
    yield 0, 0
    for i, j in combinations(range(7), 2):
        for a, b in product((1, 2, 3), repeat=2):
            yield tuple(((a & k != 0) << i) | ((b & k != 0) << j) for k in (1, 2))


PAULIS = tuple(masks())
BALL = tuple(i for i in range(128) if i.bit_count() <= 2)


def images(f):
    for flip, phase in PAULIS:
        yield {i ^ flip: -x if (i & phase).bit_count() % 2 else x
               for i, x in f.items()}


def enlarge(base, cols, limit=128):
    """Stop at limit. This is used only to discard a test already above its threshold."""
    pivots = dict(base)
    for v in cols:
        while v:
            j = min(v)
            if j not in pivots:
                d = gcd(*v.values())
                pivots[j] = {k: z//d for k, z in v.items()}
                if len(pivots) >= limit:
                    return pivots
                break
            u = pivots[j]
            a, b = u[j], v[j]
            d = gcd(a, b)
            a, b = a//d, b//d
            v = {k: value for k in v.keys() | u.keys()
                 if (value := a*v.get(k, 0) - b*u.get(k, 0))}
    return pivots


def tests(f):
    yield 'ball', 0, 2, (state(i) for i in BALL)
    # Keeping one side, omitting the vacuum, leaves a product across A|B.
    for mask in (112, 15):
        u = {i: x for i, x in f.items() if i & mask}
        require(u, 'empty side')
        yield 'side', mask, 2, images(u)
    for w in (2, 3):
        for sites in combinations(range(7), w):
            m = sum(1 << j for j in sites)
            yield 'slice', m, 5-w, (state(i) for i in range(128) if not i & m)


def prove(name, g, h):
    f = {16*i: x for i, x in g.items()} | h
    require(0 not in g and all(f.values()), name)
    base = enlarge({}, images(f))
    r = len(base)
    for kind, m, minimum, columns in tests(f):
        gain = len(enlarge(base, columns, r+minimum)) - r
        if gain < minimum:
            return [list(name), sorted(f.items()), r, kind, m, gain]
    raise ArithmeticError(('no obstruction', name, f))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='emit the full records for independent verification')
    args = parser.parse_args()
    require(len(set(PAULIS)) == len(PAULIS) == 190 and len(BALL) == 29, 'error set')
    results = [prove(*x) for x in cases()]
    results.sort(key=lambda x: x[0])
    require(len(set(tuple(r[0]) for r in results)) == len(results) == 285, 'case inventory')
    data = json.dumps(results, separators=(',', ':'))
    if args.json:
        print(data)
    else:
        print('Verified', len(results), 'integer cases.')
        for code in 'FQCEISL':
            counts = Counter((kind if kind != 'slice' else str(m.bit_count())+'-site')
                             for name, _, _, kind, m, _ in results if name[0] == code)
            print(code, *(counts[k] for k in ('ball', 'side', '2-site', '3-site')))
        print('SHA256', sha256(data.encode('ascii')).hexdigest())


if __name__ == '__main__':
    main()
