"""Independently check a span certificate, with the two sides of each cut exchanged."""
import argparse
from fractions import Fraction
import hashlib
import itertools as it
import json
from math import lcm
from pathlib import Path
import re
import sys

WORDS = tuple(map("".join, it.product("01", repeat=7)))
Z = (0, 0)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    d = dict(pairs)
    check(len(d) == len(pairs), "repeated key")
    return d


def scalar(x):
    u = x if type(x) is list else [x, 0]
    check(len(u) == 2 and all(type(a) is int or (type(a) is str and re.fullmatch(
        r"[+-]?\d+(?:/[1-9]\d*)?", a, re.ASCII)) for a in u), "entry")
    return tuple(Fraction(a) for a in u)


def times(u, v):
    a, b = u
    c, d = v
    return a*c-b*d, a*d+b*c


def total(iters):
    a, b = 0, 0
    for c, d in iters:
        a += c
        b += d
    return a, b


def normalize(v):
    check(any(t != Z for t in v), "zero vector")
    x, y = next(z for z in v if z != Z)
    ratio = (x/(x*x+y*y), -y/(x*x+y*y))
    w = [times(t, ratio) for t in v]
    denom = lcm(*(s.denominator for t in w for s in t))
    return {word: (int(a*denom), int(b*denom)) for word, (a, b) in zip(WORDS, w)}


def vectors(data):
    a = json.loads(data, object_pairs_hook=unique)
    check(type(a) is dict and len(a) == 1, "one input key required")
    g = next(iter(a))
    v = a[g]
    check(type(v) is list and v, "need an array")
    if g == "rows":
        check(len(v) == 128 and all(type(t) is list and t and len(t) == len(v[0]) for t in v),
              "row shape")
        return [normalize(list(map(scalar, col))) for col in zip(*v)]
    check(g == "columns" and all(type(col) is dict and set(col) <= set(WORDS) for col in v), "columns")
    return [normalize([scalar(col.get(w, 0)) for w in WORDS]) for col in v]


def generators(cols):
    # Complex rank by rational elimination on pairs of real rows.
    basis = {}
    kept = []
    for v in cols:
        before = len(basis)
        for k in (0, 1):
            x = {}
            for i, (a, b) in enumerate(v.values()):
                c, d = (a, b) if k == 0 else (-b, a)
                if c:
                    x[2*i] = c
                if d:
                    x[2*i+1] = d
            while x:
                h = min(x)
                if h not in basis:
                    basis[h] = {i: Fraction(a, x[h]) for i, a in x.items()}
                    break
                r = x[h]
                for i, y in basis[h].items():
                    t = x.get(i, 0)-r*y
                    if t:
                        x[i] = t
                    else:
                        x.pop(i, None)
        check(len(basis)-before in (0, 2), 'real dimension')
        if len(basis) > before:
            kept.append(v)
    return kept


# Independent polynomial representation. Each key is a tuple of
# coefficient indices with repetitions, sorted after multiplication.
def add(a, b, sign=1):
    r = a.copy()
    for k, (x, y) in b.items():
        u, v = r.get(k, Z)
        val = (u+sign*x, v+sign*y)
        if val == Z:
            r.pop(k, None)
        else:
            r[k] = val
    return r


def multiply(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            ij = tuple(sorted(i+j))
            out[ij] = total((out.get(ij, Z), times(x, y)))
    return {k: v for k, v in out.items() if v != Z}


def cross(a, b):
    def component(i, j):
        return add(multiply(a[i], b[j]), multiply(a[j], b[i]), -1)
    return [component(1, 2), component(2, 0), component(0, 1)]


def independent(rows, bound):
    """Extend the list of independent rows by taking exterior products."""
    blade = {(): {(): (1, 0)}}
    chosen = []
    for i, row in enumerate(rows):
        r = {}
        for j, u in enumerate(row):
            if not u:
                continue
            for key, v in blade.items():
                if j not in key:
                    t = tuple(sorted(key+(j,)))
                    sign = (-1)**sum(a > j for a in key)
                    r[t] = add(r.get(t, {}), multiply(u, v), sign)
        if any(r.values()):
            chosen.append(i)
            blade = {k: v for k, v in r.items() if v}
            if len(chosen) == bound:
                break
    return chosen


def matrix(f, sites):
    # Use strings and put the chosen bits on the column side.
    m = [[{} for _ in range(2**len(sites))] for _ in range(2**(7-len(sites)))]
    for word, value in f.items():
        j = int(''.join(word[t] for t in sites), 2)
        i = int(''.join(c for t, c in enumerate(word) if t not in sites), 2)
        m[i][j] = value
    return m


def equations(p, q):
    # Products are precisely the tensors for which redistributing bits
    # between two coordinates leaves their product invariant. Use values
    # at 0 and infinity and polarize at 1.
    s = [add(x, y) for x, y in zip(p, q)]
    for i, j in it.combinations(range(len(p)), 2):
        b = i ^ j
        if b & (b-1) == 0:
            continue
        for l in range(b.bit_length()):
            if b >> l & 1 and (i >> l & 1) == 0:
                k, m = i ^ (1 << l), j ^ (1 << l)
                def value(v):
                    return add(multiply(v[i], v[j]), multiply(v[k], v[m]), -1)
                a, c = value(p), value(q)
                d = add(add(value(s), a, -1), c, -1)
                if a or d or c:
                    yield a, d, c


def roots(m, basis):
    # Start on the four-bit side. The other program starts with three bits.
    i, j = basis
    r, s = m[i], m[j]
    a, b = independent(zip(r, s), 2)
    p = [t[a] for t in m]
    q = [t[b] for t in m]
    u = [add(multiply(p[i], x), multiply(p[j], y), -1) for x, y in zip(s, r)]
    v = [add(multiply(q[i], x), multiply(q[j], y), -1) for x, y in zip(s, r)]
    first = point = None
    for eq in it.chain(equations(p, q), equations(u, v)):
        if first is None:
            first = eq
        elif point is None:
            y = cross(first, eq)
            if any(y):
                point = y
                if multiply(y[0], y[2]) != multiply(y[1], y[1]):
                    return False
        else:
            z, t, w = eq
            value = add(multiply(z, point[0]), multiply(t, point[1]))
            if add(value, multiply(w, point[2])):
                return False
    return True


def test(f, side):
    m = matrix(f, side)
    basis = independent(m, 3)
    if len(basis) == 1:
        return 'rank_one'
    if len(basis) == 2 and roots(m, basis):
        return 'product_lines'
    return None


def symbolic(cols):
    return {w: {(i,): c[w] for i, c in enumerate(cols) if c[w] != Z} for w in WORDS}


def sample(cols):
    point = {}
    for w in WORDS:
        z = total(times((i+3, 1-i), c[w]) for i, c in enumerate(cols))
        point[w] = {(): z} if z != Z else {}
    return point


def verify(data, record):
    obj = json.loads(record, object_pairs_hook=unique)
    cols = generators(vectors(data))
    d = len(cols)
    f = symbolic(cols)
    check(type(obj) is dict and type(obj.get('dimension')) is int, 'record')
    expected = {'format': 'cuts-1', 'input_sha256': hashlib.sha256(data).hexdigest(),
                'dimension': d, 'status': 'excluded'}
    reason = obj.get('reason')
    pairs = list(it.combinations(range(7), 2))
    if reason == 'all_pairs_singular':
        check(all(len(independent(matrix(f, pair), 4)) < 4 for pair in pairs), 'full pair')
        expected.update(reason=reason)
    elif reason in ('rank_one', 'product_lines'):
        a = obj.get('sites')
        check(type(a) is list and len(a) == 3 and all(type(i) is int and 0 <= i < 7 for i in a)
              and sorted(set(a)) == a, 'three different ordered sites')
        check(test(f, a) == reason, 'cut claim')
        expected.update(reason=reason, sites=a)
    else:
        check(reason == 'tests_passed', 'reason')
        f0 = sample(cols)
        shortcut = any(f0.values())
        check((shortcut and any(len(independent(matrix(f0, p), 4)) == 4 for p in pairs))
              or any(len(independent(matrix(f, p), 4)) == 4 for p in pairs), 'pair claim')
        for a in it.combinations(range(7), 3):
            if shortcut and test(f0, a) is None:
                continue
            check(test(f, a) is None, ('missed cut', a))
        expected.update(status='inconclusive', reason=reason)
    check(expected == obj, 'certificate fields')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON input file')
    ap.add_argument('certificate', help='JSON certificate or - for stdin')
    args = ap.parse_args()
    try:
        record = sys.stdin.buffer.read() if args.certificate == '-' else Path(args.certificate).read_bytes()
        verify(Path(args.input).read_bytes(), record)
        print('Independent verification passed.')
    except (ValueError, OSError) as exc:
        ap.error(str(exc))


if __name__ == '__main__':
    main()
