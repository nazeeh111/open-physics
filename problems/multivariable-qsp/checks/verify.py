"""Replay an MQSP certificate from its input. No imports of solve or factor.

The only shared dependencies are the scalar field and file format.
Irreducibility uses the rank of the closed rational one-form equations.
Positive witnesses are full two by two Laurent matrix products.
"""
import argparse
from itertools import combinations_with_replacement, product

from algebraic import A, read_scalar
from data import problem, read, unpack


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def terms(items):
    out = {}
    for k, c in items:
        out[k] = out.get(k, 0)+c
    return {k: c for k, c in out.items() if c}


def add(a, b):
    return terms(list(a.items())+list(b.items()))


def mul(a, b):
    return terms((tuple(x+y for x, y in zip(i, j, strict=True)), u*v)
                 for i, u in a.items() for j, v in b.items())


def adj(p, sign=1):
    return {tuple(-x for x in k): sign*a.conjugate() for k, a in p.items()}


def cc(p):
    return {k: a.conjugate() for k, a in p.items()}


def unit(a):
    return a.conjugate()*a == 1


def multiply_word(m, n, p, q, order, phases):
    demand(isinstance(order, list) and isinstance(phases, list), 'bad circuit lists')
    demand(len(order) == n and len(phases) == n+1, 'wrong word length')
    demand(all(type(j) is int and 1 <= j <= m for j in order), 'bad index')
    demand(all(unit(u) for u in phases), 'nonunit phase')
    z = (0,)*m
    half = A('1/2')

    def diagonal(u):
        return [[{z: u}, {}], [{}, {z: u.conjugate()}]]

    def mm(a, b):
        return [[add(mul(a[i][0], b[0][j]), mul(a[i][1], b[1][j]))
                 for j in range(2)] for i in range(2)]

    mat = diagonal(phases[0])
    for j, u in zip(order, phases[1:], strict=True):
        e = tuple(int(k == j) for k in range(1, m+1))
        f = tuple(-v for v in e)
        c, s = {e: half, f: half}, {e: half, f: -half}
        mat = mm(mm(mat, [[c, s], [s, c]]), diagonal(u))
    demand(mat == [[p, q], [adj(q, -1), adj(p)]], 'matrix product failed')


def prime_check(f):
    """Nullity one suffices. A reducible polynomial gives two independent forms."""
    m = len(next(iter(f)))
    active = [j for j in range(m) if any(k[j] for k in f)]
    d = max(map(sum, f))
    demand(d > 0, 'factor is a unit')
    if d == 1:
        return
    demand(len(active) > 1, 'univariate prime must be linear over C')

    # Each column puts the monomial x^a in exactly one component g_i.
    # Residual in pair (i,j) is H*d_j g_i - (d_j H)*g_i, antisymmetrized.
    pivots = {}
    nullity = 0
    for degree in range(d):
        for idx in combinations_with_replacement(active, degree):
            a = tuple(idx.count(t) for t in range(m))
            for i in active:
                col = {}
                for j in active:
                    if j == i:
                        continue
                    for b, h in f.items():
                        diff = a[j]-b[j]
                        if diff:
                            e = tuple(a[t]+b[t]-int(t == j) for t in range(m))
                            col[(min(i, j), max(i, j), e)] = h*(diff if i < j else -diff)
                while col:
                    k = min(col)
                    if k not in pivots:
                        pivots[k] = {p: v/col[k] for p, v in col.items()}
                        break
                    c = col[k]
                    for p, v in pivots[k].items():
                        y = col.get(p, 0) - c*v
                        if y:
                            col[p] = y
                        else:
                            col.pop(p, None)
                else:
                    nullity += 1
                    demand(nullity <= 1, 'closed-form rank too small for a prime')
    demand(nullity == 1, 'missing logarithmic derivative')


def dims(p, m):
    return tuple(max([0]+[abs(x[j]) for x in p]) for j in range(m))


def encode(p, d, raw=False):
    fac = 1 if raw else 2
    return {tuple((v+b)//fac for v, b in zip(k, d, strict=True)): a for k, a in p.items()}


def check_checkpoint(doc, cert, raw):
    m, n, p = problem(doc)
    demand(cert['mode'] == ('raw' if raw else 'squared'), 'factor mode mismatch')
    d = dims(p, m)
    t = encode(p, d, raw)
    md = tuple(2*x if raw else x for x in d)
    target = add(mul(t, cc(t)), {md: A(-1)})
    lead = read_scalar(cert['leading'])
    demand(target and lead == target[max(target)] and lead.positive(), 'bad leading scalar')
    factors, value = [], {(0,)*m: lead}
    demand(isinstance(cert['factors'], list), 'bad factor array')
    for item in cert['factors']:
        demand(isinstance(item, list) and len(item) == 2, 'bad factor entry')
        poly, e = item
        g = unpack(poly, m)
        demand(g and g[max(g)] == 1 and all(min(k) >= 0 for k in g), 'monic factor required')
        demand(type(e) is int and e > 0, 'bad multiplicity')
        demand(all(g != other for other, _ in factors), 'duplicate factor')
        prime_check(g)
        factors.append((g, e))
        for _ in range(e):
            value = mul(value, g)
    demand(value == target, 'wrong residual factorization')
    return lead, factors


def all_splits(lead, factors, d, raw):
    """Enumerate conjugate splits, then check reversal and the actual polynomial."""
    m = len(d)
    fs = [f for f, e in factors]
    dims_choice = []
    for j, (f, e) in enumerate(factors):
        k = fs.index(cc(f))
        demand(e == factors[k][1], 'conjugate multiplicity mismatch')
        if j < k:
            dims_choice.append([{j: c, k: e-c} for c in range(e+1)])
        if j == k:
            if e % 2:
                return
            dims_choice.append([{j: e//2}])
    inverse = []
    for f in fs:
        bound = dims(f, m)
        rev = {tuple(t-j for t, j in zip(bound, k, strict=True)): a for k, a in f.items()}
        inverse.append(fs.index({k: a/rev[max(rev)] for k, a in rev.items()}))
    for groups in product(*dims_choice):
        powers = [0]*len(fs)
        for g in groups:
            for i, a in g.items():
                powers[i] = a
        if any(powers[j] != powers[k] for j, k in enumerate(inverse)):
            continue
        h = {(0,)*m: lead.sqrt()}
        for f, count in zip(fs, powers, strict=True):
            for _ in range(count):
                h = mul(h, f)
        q = {tuple((1 if raw else 2)*k[j]-d[j] for j in range(m)): a
             for k, a in h.items()}
        if any(any((k[j]+d[j]) % 2 for j in range(m)) for k in q):
            continue
        if q == {tuple(-x for x in k): -a for k, a in q.items()}:
            yield tuple(powers), q


def rejection(p, q, d):
    """Replay stripping on ordinary polynomials with variable denominators."""
    a, b, m = encode(p, d), encode(q, d), len(d)
    w = list(d)
    for t in range(sum(d)):
        if any(dims(poly, m) != tuple(w) for poly in (a, b)):
            return 'degree', t
        for j, top in enumerate(w):
            if not top:
                continue
            nonzero = [k for k in b if k[j] == top]
            if not nonzero:
                continue
            k = nonzero[0]
            ratio = a.get(k, A())/b[k]
            if unit(ratio) and all(a.get(e, 0) == ratio*b.get(e, 0)
                                   for e in set(a) | set(b) if e[j] == top):
                break
        else:
            return 'face', t
        u = ratio.sqrt()
        z = (0,)*m
        r = tuple(-int(i == j) for i in range(m))
        # Inverse polynomial signal divided by y_j. Evaluate by convolution.
        diag, off = {z: A('1/2'), r: A('1/2')}, {z: A('-1/2'), r: A('1/2')}
        a, b = mul(a, {z: u.conjugate()}), mul(b, {z: u})
        a, b = add(mul(a, diag), mul(b, off)), add(mul(a, off), mul(b, diag))
        demand(all(min(e) >= 0 for e in set(a) | set(b)), 'failed divisibility')
        w[j] -= 1
    demand(b or set(a) != {(0,)*m} or not unit(a[(0,)*m]), 'rejected pair succeeds')
    return 'terminal', sum(d)


def verify_class(m, n, p, q, d, key, record):
    demand(add(mul(p, adj(p)), mul(q, adj(q))) == {(0,)*m: A(1)}, 'bad norm')
    demand(key in ('accepted', 'rejected'), 'unknown outcome')
    if key == 'accepted':
        demand(set(record) == {'powers', 'Q', 'order', 'phases'}, 'bad acceptance fields')
        demand(q == unpack(record['Q'], m), 'wrong representative')
        demand(isinstance(record['phases'], list), 'bad phase array')
        multiply_word(m, n, p, q, record['order'], list(map(read_scalar, record['phases'])))
    else:
        demand(set(record) == {'powers', 'reason', 'peeled'}, 'bad rejection fields')
        demand(type(record['peeled']) is int and
               rejection(p, q, d) == (record['reason'], record['peeled']),
               'failed to reproduce rejection')


def verify(doc, cert):
    m, n, p = problem(doc)
    d = dims(p, m)
    z = (0,)*m
    initial = {
        'inversion': p != {tuple(-i for i in e): a for e, a in p.items()},
        'endpoint': not unit(sum(p.values(), A())),
        'parity': any(any((i+j) % 2 for i, j in zip(e, d, strict=True)) for e in p),
        'length': n < sum(d) or (n-sum(d)) % 2 == 1,
    }
    demand(isinstance(cert, dict), 'expected a certificate object')
    reason = cert['reason']
    if reason in initial:
        demand(initial[reason] and cert == {'result': 'no', 'reason': reason},
               'false initial obstruction')
        return
    demand(not any(initial.values()), 'missed initial obstruction')
    demand(isinstance(cert['accepted'], list), 'bad acceptance list')
    if reason == 'unit':
        demand(set(cert) == {'accepted', 'result', 'reason'}, 'bad unit fields')
        demand(set(p) == {z} and cert['result'] == 'yes' and len(cert['accepted']) == 1,
               'wrong unit case')
        w = cert['accepted'][0]
        demand(set(w) == {'Q', 'order', 'phases'} and w['Q'] == [], 'nonzero unit complement')
        demand(isinstance(w['phases'], list), 'bad phase array')
        multiply_word(m, n, p, {}, w['order'], list(map(read_scalar, w['phases'])))
        return
    demand(reason == 'factorization' and sum(d) > 0, 'unknown case')
    demand(set(cert) == {'mode', 'result', 'reason', 'leading', 'factors', 'accepted', 'rejected'},
           'bad factor certificate fields')
    demand(isinstance(cert['rejected'], list), 'bad rejection list')
    raw = cert['mode'] == 'raw'
    lc, fac = check_checkpoint(doc, cert, raw)
    left = dict(all_splits(lc, fac, d, raw))
    for key in ('accepted', 'rejected'):
        for record in cert[key]:
            powers = record['powers']
            demand(isinstance(powers, list) and all(type(i) is int for i in powers)
                   and tuple(powers) in left,
                   'extra or duplicate class')
            q = left.pop(tuple(powers))
            verify_class(m, n, p, q, d, key, record)
    demand(not left, 'missing phase class')
    demand(cert['result'] == ('yes' if cert['accepted'] else 'no'), 'wrong decision')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('proof')
    args = parser.parse_args()
    verify(read(args.input), read(args.proof))
    print('Verified', args.input)
