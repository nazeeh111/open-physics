"""Integer witnesses for projection onto a single parity sector.

The local permutation and swap matrices are shared with the earlier
three-copy verifier. All syndrome and error weights are checked here.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE if (HERE / 'parity.py').is_file() else HERE.parent.parent / 'checks'
sys.path.insert(0, str(SOURCE))
from parity import check, group, fourier, letters, ops, linear


def parse(r, name):
    check(isinstance(name, str) and len(name) == 7 and
          all(x in '0123456789' for x in name[:r]) and
          all(x in '01234' for x in name[r:]), 'bad word')
    w = tuple(map(int, name))
    return w[:r], w[r:]


@lru_cache(None)
def fold(a, b):
    u = [letters[1][i] for i in a]
    v = [letters[0][i] for i in b]
    if sum(all(z) for z in u + v) % 2:
        return None
    if any(sum(t[k] == 1 for t in u) % 2 for k in range(3)):
        return None

    def shift(t, k):
        return tuple(x if j == k else 2-x for j, x in enumerate(t))

    def permute(w, g):
        return tuple(sorted(tuple(t[j] for j in g) for t in w))

    return min((permute([shift(t, k) for t in u] if k != 3 else u, g),
                permute(v, g)) for g in permutations(range(3)) for k in range(4))


def repname(key):
    a, b = key
    return ''.join(str(letters[j].index(t)) for j, w in ((1, a), (0, b)) for t in w)


def profile(r, name):
    a, b = parse(r, name)
    u = [letters[1][i] for i in a]
    v = [letters[0][i] for i in b]
    check(all(z[2] == 0 for z in u + v) and
          sum(z[0] != 0 for z in u + v) <= 2 and
          sum(z[0] == 1 for z in u) % 2 == 0, 'invalid compressed error')
    return (sum(z[0] == 1 for z in u), sum(z[0] == 2 for z in u),
            sum(z[0] == 1 for z in v))


def positive(r, accumulator, lab, vector, weight):
    check(type(weight) is int and weight > 0 and
          all(type(z) is int for z in vector), 'integer probe')
    mode = lab[0]
    if mode == 'sq':
        a, b = parse(r, lab[1])
        check(vector == [1] and any(
            all(not letters[1][x][j] for x in a) and
            all(not letters[0][x][j] for x in b) for j in range(3)), 'square')
        accumulator[fold(a, b)] += weight
        return
    check(mode in ('a', 'b', 'c', 'h') and len(lab) == 6 and
          all(type(j) is int for j in lab[1:]), 'probe type')
    terms = [(3, (0, 1, 2)), (-1, (1, 0, 2))] if mode == 'h' else ops[mode]
    for scale, order in terms:
        m, A = group(1, order, mode != 'a', tuple(lab[1:4]), r)
        d, B = group(0, order, mode != 'a', tuple(lab[4:]), 7-r)
        check(len(vector) == m*d, 'probe length')
        for (h, k), second in B.items():
            first = linear((vector[i*d+h] * vector[j*d+k], f)
                           for (i, j), f in A.items() if vector[i*d+h] and vector[j*d+k])
            for a, x in first.items():
                for b, y in second.items():
                    accumulator[fold(a, b)] += weight*scale*x*y


def lower(r, data, observe=None):
    row = Counter()
    for lab, v, c in data['tests']:
        check(type(c) is int and c > 0, 'probe multiplier')
        positive(r, row, lab, v, 128*c)
    weight = 0
    for name, c in data['neg']:
        profile(r, name)
        check(type(c) is int and c > 0, 'defect multiplier')
        weight += c
        a, b = parse(r, name)
        row[fold(a, b)] += 128*c
        for u, x in fourier(a, 1).items():
            for v, y in fourier(b, 0).items():
                row[fold(u, v)] -= 3*c*x*y
    row.pop(None, None)
    if observe is not None:
        for name, z in sorted((repname(k), t) for k, t in row.items() if t):
            observe(name, z)
    c0 = row.pop(fold((0,)*r, (0,)*(7-r)), 0)
    tail = sum(abs(z) for z in row.values())
    check(weight > 0 and c0 + tail < 0, 'no positive lower bound')
    return c0, tail, 128*weight


def canonical(r, a, b, c):
    return (a, min(b, r-a-b), c) if a % 2 == 0 else None


def characters(r, t):
    a, b, c = t
    poly = {(0, 0, 0): 1}
    factors = [(r-a-b, 2, 1, 0), (a, 0, -1, 0), (b, -2, 1, 0),
               (7-r-c, 0, 0, 3), (c, 0, 0, -1)]
    for n, x, y, z in factors:
        for _ in range(n):
            new = defaultdict(int)
            for (i, j, k), u in poly.items():
                new[i, j, k] += u
                if x:
                    new[i+1, j, k] += x*u
                if y:
                    new[i, j+1, k] += y*u
                if z:
                    new[i, j, k+1] += z*u
            poly = new
    return poly


def upper(r, data, observe=None):
    reps = [(a, b, c) for a in range(0, r+1, 2)
            for b in range((r-a)//2 + 1) for c in range(8-r)]
    out = [0]*len(reps)
    tests = {}
    for i, t in enumerate(reps):
        Q = [128*int(j == i) for j in range(len(reps))]
        B = [0]*len(reps)
        S = [0]*len(reps)
        for h, v in characters(r, t).items():
            w = canonical(r, *h)
            if w is not None:
                j = reps.index(w)
                B[j] += v
                S[j] += (-1)**sum(h)*v
        if i == 0:
            unit, top = Q, B
        tests['sq', i] = Q
        tests['cap', i] = [x-y for x, y in zip(unit, Q)]
        tests['F', i] = B
        tests['J', i] = S
        tests['rank', i] = [3*x-y for x, y in zip(B, Q)]
        tests['mixed', i] = [x+y-2*z for x, y, z in zip(unit, Q, B)]
        tests['zero', i] = [x-y for x, y in zip(top, B)]

    def add(k, i, c):
        check((k, i) in tests and type(c) is int and c > 0, 'upper probe')
        for j, v in enumerate(tests[k, i]):
            out[j] += c*v

    weight = 0
    for name, c in data['neg']:
        i = reps.index(canonical(r, *profile(r, name)))
        add('rank', i, c)
        weight += c
    for k, i, c in data['upper']:
        check(type(i) is int, 'upper index')
        add(k, i, c)
    if observe is not None:
        for i, v in enumerate(out):
            observe(i, v)
    return out[0], sum(max(0, v) for v in out[1:]), 128*weight
