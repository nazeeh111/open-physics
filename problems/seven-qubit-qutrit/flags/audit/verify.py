"""Verify a three-cut certificate using reduced operators and ordinary polynomial coefficients."""
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse
import json
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
OLD = runpy.run_path(str(ROOT / 'spaces' / 'audit' / 'verify.py'))
P = 65537
check = OLD['check']


def encode(x):
    return json.dumps(x, separators=(',', ':'), sort_keys=True).encode()


def small(z):
    a, b = z
    return (a+(b << 8)) % P


def image(A):
    # In the exact paired basis the alternating or symmetric forms use the spin-dual rows.
    return [[(-1 if i % 2 else 1)*small(z) % P for z in A[i ^ 1]]
            for i in range(len(A))]


def rows(X, singles=False):
    M = OLD['observables'](X, singles)
    even = [M['IIIIIII']]+[M[w] for w in OLD['PAIRS']]
    triangle = list(combinations(range(len(X)), 2))
    result = [[v[i][j] for i, j in triangle] for v in map(image, even)]
    return result, [image(M[w]) for w in OLD['SINGLES']] if singles else None


def restrictions(idx, width):
    for slot in range(3):
        row = []
        while len(row) < width:
            buf = sha256(bytes([idx, slot, len(row)//32])).digest()
            row.extend((x % 13-6) % P for x in buf)
        yield row[:width]


def pivots(rows):
    # Sparse elimination starting at the high end. A normalized row refers only to lower columns.
    known = {}
    for row in rows:
        r = {i: a % P for i, a in (row.items() if type(row) is dict else enumerate(row)) if a % P}
        while r:
            c = max(r)
            val = r.pop(c)
            if c not in known:
                s = pow(val, -1, P)
                known[c] = {i: -a*s % P for i, a in r.items()}
                break
            for i, a in known[c].items():
                b = (r.get(i, 0)+val*a) % P
                if b:
                    r[i] = b
                else:
                    r.pop(i, None)
    return known


def kernel(piv, size):
    ordered = sorted(piv.items())
    for i in range(size):
        if i in piv:
            continue
        v = [0]*size
        v[i] = 1
        for j, r in ordered:
            v[j] = sum(t*v[u] for u, t in r.items()) % P
        yield v


def matrix(row, m):
    it = iter(row)
    out = [[0]*m for _ in range(m)]
    for j in range(m):
        for k in range(j+1, m):
            out[j][k] = next(it)
            out[k][j] = -out[j][k] % P
    return out


def relations(Y, m, mon):
    """Take all coefficients of each 4 by 4 Pfaffian by multiplying linear forms."""
    index = {pair: i for i, pair in enumerate(mon)}
    for a, b, c, d in combinations(range(m), 4):
        out = [0]*len(mon)
        for p, q, r, t in [(a, b, c, d), (a, c, d, b), (a, d, b, c)]:
            u = [(i, y[p][q]) for i, y in enumerate(Y) if y[p][q]]
            v = [(i, y[r][t]) for i, y in enumerate(Y) if y[r][t]]
            for i, x in u:
                for j, z in v:
                    out[index[i, j] if i <= j else index[j, i]] += x*z
        yield out


def ideal(Y, m):
    n = len(Y)
    mon = list(combinations_with_replacement(range(n), 2))
    p = pivots(relations(Y, m, mon))
    return mon, p


def extend(mon, p, n):
    # Degree three in the polynomial ideal is spanned by a variable times each quadratic.
    bigger = list(combinations_with_replacement(range(n), 3))
    loc = {t: i for i, t in enumerate(bigger)}
    add = [[loc[tuple(sorted((j, *t)))] for t in mon] for j in range(n)]

    def products():
        for j, r in sorted(p.items(), reverse=True):
            for new in add:
                v = {new[t]: -x for t, x in r.items()}
                v[new[j]] = 1
                yield v

    return bigger, pivots(products())


def dimensions(Y, mon, p, m):
    # A dual coefficient vector lists entries of an invariant tensor, without multinomial factors.
    n = len(Y)
    loc = {t: i for i, t in enumerate(mon)}
    endings = list(combinations_with_replacement(range(n), len(mon[0])-1))
    slices = [[loc[tuple(sorted((*t, a)))] for a in range(n)] for t in endings]
    C = pivots([v[j] for j in indices] for v in kernel(p, len(mon)) for indices in slices)
    generators = []
    for j, row in C.items():
        vec = [-row.get(i, 0) % P for i in range(n)]
        vec[j] = 1
        for chunk in zip(*Y):
            generators.append([sum(u*v for u, v in zip(vec, z)) % P for z in zip(*chunk)])
    return [len(C), len(pivots(generators))]


def mul(A, B):
    C = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) % P for col in C] for row in A]


def chosen(F):
    found = []
    for j in [i for a in [2, 0, 1] for i in range(21) if i % 3 == a]:
        if len(pivots([sum(F[t], []) for t in found+[j]])) > len(found):
            found.append(j)
        if len(found) == 7:
            break
    return found


def third_rows(Y, F, indices, count, mon):
    """Expand tr(B_i F B_j G B_l H) directly in the ordinary degree-three monomials."""
    n = len(Y)
    loc = {t: i for i, t in enumerate(mon)}
    terms = [(i, j, k, loc[tuple(sorted((i, j, k)))]) for i, j, k in product(range(n), repeat=3)]
    table = {}

    def images(i):
        if i not in table:
            table[i] = [mul(A, F[i]) for A in Y]
        return table[i]

    for a, b, c in list(combinations(indices, 3))[:count]:
        if any(not any(any(v) for v in F[h]) for h in (a, b, c)):
            yield {}
            continue
        first = [[sum(mul(U, V), []) for V in images(b)] for U in images(a)]
        last = [sum((list(r) for r in zip(*A)), []) for A in images(c)]
        row = [0]*len(mon)
        for i, j, k, t in terms:
            row[t] += sum(x*y for x, y in zip(first[i][j], last[k]))
        yield row


def special(X, proof, data):
    check(type(proof) is dict and set(proof) == {'columns', 'test'}, 'witness keys')
    v = proof['columns']
    check(type(v) is list and len(v) == 3 and
          all(type(col) is list and len(col) == len(X) and
              all(type(z) is list and len(z) == 2 and all(type(a) is int for a in z)
                  for z in col) for col in v), 'witness coefficients')
    C = [OLD['mix'](w, X) for w in v]
    raw = encode(dict(rows=list(zip(*C))))
    cert = OLD['verify'](raw, encode(proof['test']))
    check(cert['spin_dimension'] == 6 and cert['pairs'] in ('circle', 'two'),
          'requires a six-plane with a pair solution')
    frame = [[tuple(v.get(k, [0, 0])) for k in OLD['WORDS']] for v in cert['frame']]
    original = OLD['original'](data, frame, cert)
    return cert['pairs'], cert['full'], original


def inspect(data, proof):
    X = OLD['close'](OLD['inputs'](data), OLD['spin'])
    m = len(X)
    out = dict(format='three-cuts-1', input_sha256=sha256(data).hexdigest(),
               spin_dimension=m if m < 22 else 'at_least_22')

    def end(reason, pair='unknown', full='unknown'):
        return dict(out, reason=reason, pairs=pair, full=full)

    if m <= 6:
        cert = OLD['verify'](data, encode(proof['test']))
        out['test'] = cert
        return end('six_or_less', cert['pairs'], cert['full'])
    if m >= 22:
        return end('limit')
    width = m*(m-1)//2
    R, unused = rows(X)
    k = width-len(pivots(R))
    out['kernel_upper'] = k
    if k < 8:
        return end('rank', 'none', 'none')
    if k <= 10:
        cert = OLD['verify'](data, encode(proof['test']))
        out['test'] = cert
        return end('small_kernel', cert['pairs'], cert['full'])
    if k > 18:
        return end('limit')
    steps = proof['steps']
    check(type(steps) is list and 0 < len(steps) <= 256 and type(proof['singles']) is bool,
          'cut list')
    out.update(steps=[], singles=proof['singles'])
    start = steps[0]['index']
    odd = None
    for j, step in enumerate(steps):
        i = step['index']
        check(type(i) is int and 0 <= i == start+j < 256, 'cut index')
        M = list(kernel(pivots(R+list(restrictions(i, width))), width))
        n = len(M)
        part = dict(index=i, after_cuts=n)
        out['steps'].append(part)
        if n < 5:
            return end('pair_exclusion', 'none', 'none')
        Y = [matrix(v, m) for v in M]
        mon, p = ideal(Y, m)
        h = len(mon)-len(p)
        part['quadratic'] = h
        for degree in [2, 3]:
            if degree == 3:
                if n*part['quadratic'] > 440:
                    break
                mon, p = extend(mon, p, n)
                h = len(mon)-len(p)
                part['cubic'] = h
            if h < 6:
                return end('pair_exclusion', 'none', 'none')
            if h == 6:
                r, l = dimensions(Y, mon, p, m)
                part['support'] = [r, l]
                if r > 5 or l > 6:
                    return end('pair_exclusion', 'none', 'none')
                if 'witness' in step and ('cubic' not in step or degree == 3):
                    pairs, full, smaller = special(X, step['witness'], data)
                    part['witness'] = step['witness']
                    out['original'] = smaller
                    return end('recovered', pairs, full)
            if degree == 3 and h <= 45 and out['singles']:
                if odd is None:
                    odd = rows(X, True)[1]
                count = step['triples']
                ids = chosen(odd)
                size = len(list(combinations(ids, 3)))
                check(type(count) is int and 0 <= count <= size, 'triple count')
                v = list(kernel(p, len(mon)))
                constraints = [[sum(a*b for a, b in zip(row, z)) % P for z in v]
                               if row else [] for row in third_rows(Y, odd, ids, count, mon)]
                r = h-len(pivots(constraints))
                check(count == size or r < 6, 'premature stop')
                part.update(axes=ids, triples=count, with_singles=r)
                if r < 6:
                    return end('full_exclusion', 'unknown', 'none')
    return end('unresolved')


def verify(data, raw):
    try:
        proof = json.loads(raw, object_pairs_hook=OLD['unique'])
        check(type(proof) is dict and proof.get('format') == 'three-cuts-1', 'format')
        check(proof.get('input_sha256') == sha256(data).hexdigest(), 'input differs')
        expected = inspect(data, proof)
        check(encode(proof) == encode(expected), 'record does not match independent computation')
        return expected
    except (ArithmeticError, KeyError, TypeError, IndexError, RecursionError) as e:
        raise ValueError('invalid record or input') from e


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('record', nargs='?', default='-')
    args = parser.parse_args()
    try:
        raw = sys.stdin.buffer.read() if args.record == '-' else Path(args.record).read_bytes()
        out = verify(Path(args.input).read_bytes(), raw)
        print('Verified for the specified span and its spin reversal.')
        print('Pairs', out['pairs'], '· All tests', out['full'])
    except (OSError, ValueError) as e:
        parser.error(str(e))
