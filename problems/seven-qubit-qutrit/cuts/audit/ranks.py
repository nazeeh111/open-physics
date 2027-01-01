"""Rebuild each case independently. Certify both ranks using modular
independence and integer relations checked against the original columns.

Usage: python3 -IB checks/ranks.py --json | python3 -IB audit/ranks.py
"""
from hashlib import sha256
from itertools import combinations, product
import json
from math import lcm, isqrt
import sys


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def word(s, shift):
    return sum(1 << (shift+int(digit)-1) for digit in s.lstrip('-'))


def terms(descriptor, shift):
    return {word(s, shift): -1 if s.startswith('-') else 1 for s in descriptor.split()}


def inventory():
    three = {'T0': '123', 'T1': '123 1', 'T2': '123 1 2', 'T3': '123 1 2 3',
             'T*': '123 -1 2 3', 'D': '12 13 23', 'D+': '12 13 23 123',
             'P': '12 13', 'R': '12 13 3', 'M': '12 3', 'W': '1 2 3',
             'd': '12', 'w': '1 2'}
    fixed = 'T0 T1 D P R M W'.split()
    regular = fixed + ['T2', 'd', 'w']
    table = {}

    def enter(section, a, b, c, descriptor):
        v = terms(three[a], 4)
        v.update(terms(descriptor, 0))
        if c:
            v[0] = c
        label = (section, a, b, c)
        check(label not in table, label)
        table[label] = v

    for i, first in enumerate(fixed):
        for second in fixed[i:]:
            for c in (0, 1):
                enter('F', first, second, c, three[second])
    for j, pattern in enumerate(['1234', '1234 12', '1234 12 13', '1234 12 13 23']):
        for a, c in product(regular, [0, 1]):
            enter('Q', a, j, c, pattern)
        enter('Q', 'T*', j, 2, pattern)
    for a in ['D+', 'T1', 'T0', 'P', 'd', 'D']:
        enter('C', a, 0, 0, '134 234')
        enter('C', a, 1, 0, '134 234 1 2')
    for j, pattern in enumerate(['134 234', '134 234 3', '134 234 3 4']):
        for a, c in product(regular, [0, 1]):
            enter('E', a, j, c, pattern)
    for j, pattern in enumerate(['12 3 4', '12 13 4', '12 13 4 2']):
        for a in regular:
            enter('I', a, j, 0, pattern)
    for j, pattern in enumerate(['12 13 14', '12 13 14 2']):
        for a, c in product(set(regular) - {'w', 'W'}, [0, 1]):
            enter('S', a, j, c, pattern)
    for a in regular + ['T3']:
        enter('L', a, 0, 0, '1 2 3 4')
    check(len(table) == 285, 'unexpected chart count')
    return table


def act(v, i, letter):
    """Use the matrix units that raise and lower, together with Z."""
    m = 2**i
    if letter == 0:
        return {j: -a if j & m else a for j, a in v.items()}
    if letter == 1:
        return {j+m: a for j, a in v.items() if not j & m}
    return {j-m: a for j, a in v.items() if j & m}


def orbit(v):
    out = [v]
    for i, j in combinations(range(7), 2):
        for first, second in product(range(3), repeat=2):
            out.append(act(act(v, i, first), j, second))
    return out


PRIME = 1000000007


def combine(x, a, y):
    for j, b in y.items():
        q = (x.get(j, 0) - a*b) % PRIME
        if q:
            x[j] = q
        else:
            x.pop(j, None)


def lift(x):
    """Find a small fraction congruent to x. Every answer is checked over Z below."""
    t, u, a, b = PRIME, x, 0, 1
    while u > isqrt(PRIME//2):
        q, r = divmod(t, u)
        t, u, a, b = u, r, b, a-q*b
    check(b and (b*x-u) % PRIME == 0, 'failed rational reconstruction')
    return u, b


def certify(columns, expected):
    # RREF of the transpose over a finite field. Pivot count is a lower bound.
    basis = {}
    for v in reversed(columns):
        v = dict(v)
        for k in tuple(basis):
            if k in v:
                combine(v, v[k], basis[k])
        if v:
            k = max(v)
            a = pow(v[k], -1, PRIME)
            z = {j: a*t % PRIME for j, t in v.items()}
            for row in basis.values():
                if k in row:
                    combine(row, row[k], z)
            basis[k] = z
    check(len(basis) == expected, ('modular lower bound', len(basis), expected))
    # Each nonpivot i gives a relation supported only on i and the pivots.
    # Its coefficient at i is nonzero. Thus all these relations are independent.
    free = set(range(128)) - set(basis)
    for i in free:
        lifted = {k: lift(b[i]) for k, b in basis.items() if i in b}
        d = lcm(*(b for a, b in lifted.values()))
        row = {k: a*(d//b) for k, (a, b) in lifted.items()}
        row[i] = -d
        for col in columns:
            check(sum(row.get(j, 0)*c for j, c in col.items()) == 0,
                  ('invalid integer annihilator', i))
    check(expected + len(free) == 128, 'integer upper bound')


def validate(records):
    cases = inventory()
    check(type(records) is list and len(records) == len(cases), 'wrong total')
    for label, support, r, test, m, delta in records:
        check(type(label) is list and len(label) == 4, 'invalid label')
        check(all(type(t) in (str, int) for t in label), 'invalid index')
        f = cases.pop(tuple(label))
        check(json.dumps(support) == json.dumps(sorted(f.items())), ('different state', label))
        check(all(type(t) is int and 0 <= t < 128 for t in (r, m, delta)), 'invalid rank or mask')
        cols = orbit(f)
        certify(cols, r)
        if test == 'ball':
            check(m == 0 and delta < 2, 'ball')
            extra = orbit({0: 1})
        elif test == 'side':
            check(m in (15, 112) and delta < 2, 'side')
            u = {i: c for i, c in f.items() if i and i | m == m}
            check(u, 'empty factor')
            extra = orbit(u)
        else:
            w = bin(m).count('1')
            check(test == 'slice' and w in (2, 3) and delta <= 4-w, 'slice')
            extra = [{i: 1} for i in range(128) if m | i == m + i]
        certify(cols + extra, r+delta)
    check(not cases, 'unverified cases')


def main():
    records = json.load(sys.stdin)
    validate(records)
    data = json.dumps(records, separators=(',', ':'))
    print('All 570 ranks certified by modular lower bounds and integer upper bounds.')
    print('SHA256', sha256(data.encode('ascii')).hexdigest())


if __name__ == '__main__':
    main()
