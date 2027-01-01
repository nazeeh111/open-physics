"""Verify a record independently, by tracing out five qubits and using trace polynomials."""
import argparse
from fractions import Fraction as Q
import hashlib
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd, lcm
from pathlib import Path
import re
import sys

Z = (0, 0)
ONE = (1, 0)
WORDS = tuple(format(i, '07b') for i in range(128))


def check(ok, what):
    if not ok:
        raise ValueError(what)


def unique(pairs):
    result = dict(pairs)
    check(len(result) == len(pairs), "duplicate key")
    return result


def scalar(x):
    u = x if type(x) is list else [x, 0]
    check(len(u) == 2 and all(type(a) is int or (type(a) is str and re.fullmatch(
        r"[+-]?\d+(?:/[1-9]\d*)?", a, re.ASCII)) for a in u), "entry")
    return tuple(Q(a) for a in u)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(z):
    return -z[0], -z[1]


def conj(z):
    return z[0], -z[1]


def scale(s, z):
    return s*z[0], s*z[1]


def mul(x, y):
    p, q = x
    r, s = y
    return p*r-q*s, q*r+p*s


def inv(z):
    return scale(Q(1, z[0]**2+z[1]**2), conj(z))


def dot(a, b):
    x = y = 0
    for (p, q), (r, s) in zip(a, b):
        x += p*r-q*s
        y += q*r+p*s
    return x, y


def mix(t, v):
    return [dot(t, x) for x in zip(*v)]


def integral(col):
    p = next((x for x in col if x != Z), None)
    check(p, "zero column")
    vals = [mul(a, inv(p)) for a in col]
    d = lcm(*(x.denominator for v in vals for x in v))
    return [(int(x*d), int(y*d)) for x, y in vals]


def inputs(data):
    obj = json.loads(data, object_pairs_hook=unique)
    check(type(obj) is dict and len(obj) == 1, "one input key")
    k = next(iter(obj))
    v = obj[k]
    check(type(v) is list and v, "empty input")
    if k == 'rows':
        check(len(v) == 128 and all(type(r) is list and r and len(r) == len(v[0]) for r in v),
              "row dimensions")
        return [integral(list(map(scalar, col))) for col in zip(*v)]
    check(k == 'columns' and all(type(c) is dict and set(c) <= set(WORDS) for c in v),
          "columns")
    return [integral([scalar(c.get(w, 0)) for w in WORDS]) for c in v]


def table(rows):
    # Sparse Gauss-Jordan reduction, with rightmost pivots first.
    pivots = {}
    for j, v in enumerate(rows):
        r = {i: z for i, z in enumerate(v) if z != Z}
        for i, (k, base) in pivots.items():
            if i in r:
                subtract(r, r[i], base)
        if not r:
            continue
        i = max(r)
        factor = inv(r[i])
        r = {h: mul(z, factor) for h, z in r.items()}
        for k, base in pivots.values():
            if i in base:
                subtract(base, base[i], r)
        pivots[i] = j, r
    return pivots


def subtract(row, c, base):
    for h, z in base.items():
        u = add(row.get(h, Z), neg(mul(c, z)))
        if u == Z:
            row.pop(h, None)
        else:
            row[h] = u


def null(rows, n):
    tab = table(rows)
    U = []
    for j in range(n):
        if j not in tab:
            v = [Z]*n
            v[j] = ONE
            for i, (k, r) in tab.items():
                v[i] = neg(r.get(j, Z))
            U.append(integral(v))
    return U


def rank(rows):
    return len(table(rows))


def spin(v):
    # Apply [[0,-i],[i,0]] separately at each of the seven sites.
    q = list(map(conj, v))
    for i in (1, 2, 4, 8, 16, 32, 64):
        for h in range(0, 128, 2*i):
            for t in range(h, h+i):
                x, y = q[t]
                a, b = q[t+i]
                q[t], q[t+i] = (b, -a), (-y, x)
    return q


def close(vectors, flip):
    v = [z for c in vectors for z in (c, flip(c))]
    return [v[k] for k, _ in table(v).values()]


def star(u):
    return [v for a, b in zip(u[::2], u[1::2]) for v in (neg(conj(b)), conj(a))]


def reduce_pair(X, i, j):
    # Compute all entries of tr_{outside i,j} |v_b><v_a|, separately for each a,b.
    groups = [[] for _ in range(4)]
    for t, w in enumerate(WORDS):
        groups[int(w[i]+w[j], 2)].append(t)
    B = [[[v[k] for k in loc] for v in X] for loc in groups]
    return [[[[dot(list(map(conj, a)), b) for b in R] for a in L] for R in B] for L in B]


def observables(X, singles=False):
    # Entries (column, phase) of the one-qubit Pauli in each specified row.
    local = dict(I=((0, ONE), (1, ONE)), X=((1, ONE), (0, ONE)),
                 Y=((1, (0, -1)), (0, (0, 1))), Z=((0, ONE), (1, (-1, 0))))
    out = {}
    m = len(X)
    for i, j in combinations(range(7), 2):
        D = reduce_pair(X, i, j)
        for l, r in product('IXYZ', repeat=2):
            if (l == 'I') != (r == 'I') and not singles:
                continue
            w = ['I']*7
            w[i], w[j] = l, r
            key = ''.join(w)
            if key in out:
                continue
            A = [[Z]*m for _ in range(m)]
            for a, b in product((0, 1), repeat=2):
                c, z = local[l][a]
                d, y = local[r][b]
                E = D[2*a+b][2*c+d]
                t = mul(z, y)
                for u in range(m):
                    for v in range(m):
                        A[u][v] = add(A[u][v], mul(t, E[u][v]))
            out[key] = A
    check(len(out) == (211 if singles else 190), "Pauli count")
    return out


def names(w):
    return sorted((s for s in product("IXYZ", repeat=7) if s.count("I") == 7-w),
                  key=lambda s: (tuple(i for i, c in enumerate(s) if c != 'I'), s))


I = 'IIIIIII'
PAIRS = list(map(''.join, names(2)))
SINGLES = list(map(''.join, names(1)))


def exterior(ops):
    def entry(A, i, j):
        return A[i+1][j] if i % 2 == 0 else neg(A[i-1][j])
    m = len(ops[I])
    return [[entry(ops[key], i, j) for i, j in combinations(range(m), 2)]
            for key in [I]+PAIRS]


def field_rank(rows, need):
    # Same prime as the lower-rank witness, using column operations in reverse order.
    p = 65537
    piv = {}
    for col in zip(*rows[::-1]):
        v = [(x+256*y) % p for x, y in col]
        for i, r in piv.items():
            if v[i]:
                t = v[i]
                v = [(a-b*t) % p for a, b in zip(v, r)]
        if any(v):
            i = next(h for h, t in enumerate(v) if t)
            piv[i] = [(x*pow(v[i], -1, p)) % p for x in v]
        if len(piv) >= need:
            return True
    return False


def columns(forms, m):
    out = []
    for f in forms:
        cols = [[Z]*m for _ in range(m)]
        for (i, j), v in zip(combinations(range(m), 2), f):
            cols[j][i], cols[i][j] = v, neg(v)
        out.append(cols)
    return out


def sweep(N, k, m, number):
    # Use a left inverse of T. The required subspace is the unobservable part of
    # the resulting endomorphism. The solver instead takes successive preimages.
    probes = []
    for j in range(4):
        h = hashlib.sha256(bytes((number, j))).digest()
        probes.append([(x % 13-6, 0) for x in h[:m]])

    def stack(p, q):
        cols = [mix(p, A)+mix(q, A) for A in N]
        return list(zip(*cols))

    T = stack(*probes[:2])
    U = stack(*probes[2:])
    pivots = [j for j, v in table(T).values()]
    if len(pivots) != k:
        return
    A = divided([list(T[j]) for j in pivots], [list(U[j]) for j in pivots])
    residue = difference(U, 1, maps(T, A))
    constraints = []
    dims = [k]
    W = None
    while True:
        v = null(constraints+residue, k)
        if len(v) == dims[-1]:
            W = v
            break
        dims.append(len(v))
        if not v:
            return dims, []
        constraints = [[row.get(i, Z) for i in range(k)]
                       for j, row in table(constraints+residue).values()]
        residue = maps(constraints, A)
    return dims, close([mix(w, q) for q in zip(*N) for w in W], star)


def two_probes(X, N, R, k, m, out):
    out['chains'] = []
    for number in range(3):
        partial = sweep(N, k, m, number)
        if partial is None:
            out['chains'].append('singular')
            continue
        dims, S = partial
        # Intersect by adding annihilators.
        R = close(null(null(R, m)+null(S, m), m), star)
        out['chains'].append([dims, len(S), len(R)])
        if dims[-1] < 4 or len(R) < 6:
            out['reason'] = 'pencil'
            return
        if len(R) == 6:
            out['reduction'] = 'pencil'
            return [mix(v, X) for v in R]


def subset(X, rows, out):
    m = len(X)
    width = m*(m-1)//2
    if field_rank(rows, width-7):
        out.update(reason='rank', rank_lower=width-7)
        return
    N = columns(null(rows, width), m)
    k = len(N)
    out['nullity'] = k
    if k < 8:
        out['reason'] = 'dimension'
        return
    R = close([c for cols in N for c in cols], star)
    out['support'] = len(R)
    if len(R) < 6:
        out['reason'] = 'support'
        return
    if len(R) == 6:
        out['reduction'] = 'support'
        return [mix(r, X) for r in R]
    if 11 <= k <= 2*m-3:
        result = two_probes(X, N, R, k, m, out)
        if result or 'reason' in out:
            return result
    if k > 12:
        out['reason'] = 'open'
        return

    def trial(t):
        tests = [mix(t, cols) for cols in N]
        ker = null(zip(*tests), k)
        return close([mix(v, blocks) for blocks in zip(*N) for v in ker], star)

    def candidate(D, sample):
        if len(D) != 6:
            return
        B = [mix(s, X) for s in D]
        if rank(exterior(observables(B))) <= 7:
            out.update(reduction='contraction', sample=sample)
            return B

    for i in range(m):
        for j in range(i, m):
            u = [Z]*m
            u[i] = u[j] = ONE
            A = trial(u)
            result = candidate(A, [i, j])
            if result:
                return result
            if len(A) == 4:
                h = min(a for v in A for a, x in enumerate(v) if x != Z)
                for d in (1, 2, 3):
                    u[h] = add(u[h], ONE)
                    result = candidate(close(A+trial(u), star), [i, j, h, d])
                    if result:
                        return result
    out['reason'] = 'exhausted' if k <= 10 else 'open'


def maps(A, B):
    return [[dot(a, c) for c in zip(*B)] for a in A]


def trace(A):
    return sum(A[j][j][0] for j in range(len(A)))


def realtrace(A, B):
    return sum(dot(a, c)[0] for a, c in zip(A, zip(*B)))


def divided(G, W):
    # Solve G L = W column by column.
    U = []
    for b in zip(*W):
        u, = null([row+[neg(t)] for row, t in zip(G, b)], len(G)+1)
        U.append([mul(z, inv(u[-1])) for z in u[:-1]])
    return list(map(list, zip(*U)))


def coordinates(ops, spectral=False):
    rows = []
    for key, A in ops.items():
        if key in SINGLES:
            continue
        rows.append((key, [z for row in A for x in row for z in x]))
    # Choose a basis of *Hermitian* matrices, starting from the opposite end.
    rows.reverse()
    if spectral:
        rows.sort(key=lambda entry: entry[0] != I)
    independent = table(([(x, 0) for x in v] for _, v in rows))
    src = [rows[i][0] for i, _ in independent.values()]
    h = len(src)
    if not spectral and not 4 <= h <= 7:
        return src, {}
    g = {}
    for i, (key, v) in enumerate(rows):
        if key not in src:
            continue
        left = [Q(j == src.index(key)) for j in range(h)]
        z = left+[Q(t) for t in v]
        for j, a in g.items():
            if z[j]:
                z = [x-z[j]*y for x, y in zip(z, a)]
        j = next(j for j in range(h, len(z)) if z[j])
        g[j] = [x/z[j] for x in z]
    out = {}
    for key, row in rows:
        x = [Q(0)]*h+[Q(-a) for a in row]
        for j, v in g.items():
            if x[j]:
                x = [z-x[j]*a for z, a in zip(x, v)]
        check(not any(x[h:]), "coordinate mismatch")
        out[key] = x[:h]
    return src, out


def forced(ops, src, coord):
    # Newton polynomial from half traces. No alternating determinant is evaluated here.
    A = [divided(ops[I], ops[key]) for key in src]
    L = range(len(A))
    s = [Q(trace(x), 2) for x in A]
    B = [[maps(x, y) for y in A] for x in A]
    t = [[Q(trace(z), 2) for z in row] for row in B]

    def n(i, j, k):
        return (s[i]*s[j]*s[k]-s[i]*t[j][k]-s[j]*t[i][k]-s[k]*t[i][j]+
                Q(realtrace(B[i][j], A[k])+realtrace(B[j][i], A[k]), 2))

    def mat(P, Q):
        return [[sum(x*y for x, y in zip(u, v)) for v in zip(*Q)] for u in P]

    # T_i C rather than C T_i C, so both reductions use traces of products.
    cov = [[sum(v[i]*v[j]*(3 if key == I else 1) for key, v in coord.items())
            for j in L] for i in L]
    tensors = [mat([[n(i, j, k) for k in L] for j in L], cov) for i in L]
    inner = lambda a, b: sum(a[i][j]*b[j][i] for i in L for j in L)
    M = mat([[inner(a, b) for b in tensors] for a in tensors], cov)
    vector = [inner(a, M) for a in tensors]
    H = {e: sum(a*b for a, b in zip(v, vector)) for e, v in coord.items()}
    if H[I] != 0:
        return {key: H[key]/H[I] for key in H}


def difference(A, r, G):
    return [[add(u, neg(scale(r, v))) for u, v in zip(a, g)] for a, g in zip(A, G)]


def plus(A, B):
    return [[add(a, b) for a, b in zip(u, v)] for u, v in zip(A, B)]


def chart(ops, means, out):
    pivots = []
    families = []
    flat = []
    for key in PAIRS:
        B = difference(ops[key], means[key], ops[I])
        if not any(z != Z for row in B for z in row):
            continue
        L = null(B, 6)
        if len(L) != 2:
            out.update(obstruction=key)
            return
        if len(flat) < 6 and rank(flat+L) == len(flat)+2:
            flat.extend(L)
            pivots.append(key)
            families.append((L, B))
    out['pivots'] = pivots
    if len(flat) != 6:
        return
    graph = []
    P, A = families[0]
    for U, B in families[1:]:
        # Nullspace of the projection from the relation on P+U to each plane.
        F = plus(A, B)
        testing = [[dot(row, v) for v in P+U] for row in F]
        if (rank(F) != 4 or rank(testing) != 2 or rank([v[:2] for v in testing]) != 2 or
                rank([v[2:] for v in testing]) != 2):
            return
        graph.append(F)
    return [B for _, B in families], graph


def frame_from_input(raw, X, checks):
    check(type(raw) is list and len(raw) == 3 and all(type(c) is dict and
          set(c) <= set(WORDS) for c in raw), "frame labels")
    check(all(type(z) is list and len(z) == 2 and all(type(i) is int for i in z) and
              tuple(z) != Z for col in raw for z in col.values()), "expected integer frame")
    frame = [[tuple(col.get(w, Z)) for w in WORDS] for col in raw]
    check(rank(frame+list(map(spin, frame))) == 6 and rank(X+frame) == 6, "wrong six-space")
    columns = []
    for f in frame:
        u, = null(zip(*X, [neg(v) for v in f]), 7)
        check(u[-1] != Z, "input membership")
        columns.append([mul(z, inv(u[-1])) for z in u[:6]])
    ker, bridge = checks
    for v, A in zip(columns, ker):
        check(all(dot(v, row) == Z for row in A), "pivot line")
    for v, B in zip(columns[1:], bridge):
        p = list(map(add, columns[0], v))
        check(all(dot(p, row) == Z for row in B), "bridge line")
    return frame


def affine(A):
    # Twice the coefficients, reconstructed from four physical preparations.
    def prep(a, b):
        result = []
        for i, j in product(range(3), repeat=2):
            t = [mul(conj(x), y) for x, y in product((a, b), repeat=2)]
            z = dot(t, [A[i+u][j+v] for u, v in product((0, 3), repeat=2)])
            result.append(z)
        return result
    p, m = prep(ONE, Z), prep(Z, ONE)
    d = list(map(add, p, m))
    diff = lambda X, Y: [add(x, neg(y)) for x, y in zip(X, Y)]
    x = diff(prep(ONE, ONE), d)
    y = diff(prep(ONE, (0, 1)), d)
    z = diff(p, m)
    return d, list(zip(x, y, z))


def real_null(rows):
    return [[a for a, b in v] for v in null([[(x, 0) for x in row] for row in rows], 3)]


def test_axes(given, base):
    check(type(given) is list and len(given) == len(base), "parameter dimension")
    for axis in given:
        check(type(axis) is list and len(axis) == 3 and all(type(x) is int for x in axis),
              "axis type")
    check(len(real_null(given+base)) == 3-len(base) == len(real_null(given)), "axis span")
    return given


def analyze(frame, means, out, certificate):
    M = observables(frame+list(map(spin, frame)), True)
    G, H = affine(M[I])
    constraints = []
    for e in PAIRS:
        C, R = affine(difference(M[e], means[e], M[I]))
        if any(z != Z for z in C):
            out['obstruction'] = e
            return
        constraints.extend([w[a] for w in row] for row in R for a in (0, 1))
    directions = real_null(constraints)
    if not directions:
        return
    check(len(directions) == (2 if out['span'] == 4 else 1), "classification")
    out['pair_axes'] = test_axes(certificate['pair_axes'], directions)
    tr = sum(x for x, y in G[::4])
    check(tr > 0, "Gram trace")
    if len(directions) == 2:
        check(all(dot(row, [(a, 0) for a in v]) == Z for row in H for v in directions),
              "fixed Gram on the circle")
    failed = []
    for e in SINGLES:
        C, A = affine(M[e])
        co = [sum(x for x, y in col) for col in zip(*A[::4])]
        rows = []
        for v, a, g, h in zip(C, A, G, H):
            # Twice the real equations and an independent test for the imaginary part.
            rows.append([tr*x[0]-g[0]*y for x, y in zip(a, co)])
            if len(directions) == 2:
                ok = v[1] == 0
            else:
                d, = directions
                profile = sum(p*q for p, q in zip(d, co))
                skew = sum(p*q[1] for p, q in zip(d, h))
                ok = tr*v[1]*sum(p*p for p in d) == profile*skew
            if not ok:
                rows.extend([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
                break
        if any(sum(x*y for x, y in zip(t, w)) for t in rows for w in directions):
            failed.append(e)
        constraints.extend(rows)
    out['failed_somewhere'] = failed
    Q = real_null(constraints)
    out['full_axes'] = test_axes(certificate['full_axes'], Q)
    out.update(reason='sphere', pairs='circle' if len(directions) == 2 else 'two',
               full=('none', 'two', 'circle')[len(Q)])


def original(data, frame, out):
    # Annihilate the supplied span by direct subtraction at echelon pivots.
    basis = table(inputs(data))

    def mod_span(v):
        z = {i: x for i, x in enumerate(v) if x != Z}
        for j, (_, b) in basis.items():
            if j in z:
                subtract(z, z[j], b)
        return [z.get(j, Z) for j in range(128)]

    tests = [row for v in frame for row in zip(mod_span(v), mod_span(spin(v)))]
    N = null(tests, 2)
    if len(N) == 2:
        return dict(pairs=out['pairs'], full=out['full'])
    if not N:
        return dict(pairs='none', full='none')
    (a, b), = N
    t = mul(conj(a), b)
    xyz = [2*t[0], 2*t[1], mul(a, conj(a))[0]-mul(b, conj(b))[0]]
    d = gcd(*xyz)
    v = [x//d for x in xyz]

    def meets(key):
        return all(sum(z*h for z, h in zip(a, v)) == 0 for a in real_null(out[key]))

    if not meets('pair_axes'):
        return dict(pairs='none', full='none')
    return dict(pairs='one', full=('one' if meets('full_axes') else 'none'), point=v)


def expected(data, proof):
    X = close(inputs(data), spin)
    m = len(X)
    out = dict(format='spaces-1', input_sha256=hashlib.sha256(data).hexdigest(),
               spin_dimension=m, pairs='none', full='none')
    if m < 6:
        out['reason'] = 'too_small'
        return out
    if m >= 22:
        out.update(spin_dimension='at_least_22', reason='large', pairs='unknown', full='unknown')
        return out
    ops = observables(X)
    if m > 6:
        X = subset(X, exterior(ops), out)
        if X is None:
            if out['reason'] == 'open':
                out.update(pairs='unknown', full='unknown')
            return out
        ops = observables(X)
    if field_rank(exterior(ops), 8):
        out.update(reason='rank', rank_lower=8)
        return out
    src, coordinates_map = coordinates(ops)
    out['span'] = len(src)
    if not 4 <= len(src) <= 7:
        out['reason'] = 'span'
        return out
    means = forced(ops, src, coordinates_map)
    if means is None:
        out['reason'] = 'cubic'
        return out
    out['pair_means'] = {s: str(means[s]) for s in PAIRS if means[s]}
    c = chart(ops, means, out)
    if c is None:
        out['reason'] = 'kernels'
        return out
    frame = frame_from_input(proof['frame'], X, c)
    out['frame'] = proof['frame']
    out['reason'] = 'pair_equations'
    analyze(frame, means, out, proof)
    if out['reason'] == 'sphere':
        out['original'] = original(data, frame, out)
    return out


def verify(data, record):
    try:
        proof = json.loads(record, object_pairs_hook=unique)
        check(type(proof) is dict and proof.get('format') == 'spaces-1', "format")
        check(proof.get('input_sha256') == hashlib.sha256(data).hexdigest(), "input hash")
        rebuilt = expected(data, proof)
        check(json.dumps(proof, sort_keys=True) == json.dumps(rebuilt, sort_keys=True),
              "record does not match recomputation")
        return rebuilt
    except (KeyError, IndexError, TypeError, ArithmeticError, RecursionError) as e:
        raise ValueError("invalid input or record") from e


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', help='original input file')
    p.add_argument('record', nargs='?', default='-', help='JSON record, default standard input')
    args = p.parse_args()
    try:
        data = Path(args.input).read_bytes()
        record = sys.stdin.buffer.read() if args.record == '-' else Path(args.record).read_bytes()
        out = verify(data, record)
        print("Verified in the specified spin-invariant span. Pair result", out['pairs']+
              ". Full result", out['full']+".")
    except (ValueError, OSError) as e:
        p.error(str(e))
