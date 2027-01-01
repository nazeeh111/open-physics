"""Find all qutrits in a six-dimensional spin-invariant space and reduce larger searches."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product, permutations
import json
from math import gcd, lcm
from pathlib import Path
import re
import sys

ZERO = (0, 0)
ONE = (1, 0)


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(items):
    a = dict(items)
    require(len(a) == len(items), "duplicate JSON key")
    return a


def rational(s):
    if type(s) is int or (type(s) is str and re.fullmatch(r"[+-]?[0-9]+(/[1-9][0-9]*)?", s)):
        return Fraction(s)
    raise ValueError("use integers, quoted fractions, or [real, imaginary]")


def number(x):
    value = x if type(x) is list else [x, 0]
    require(len(value) == 2, "complex entries have two parts")
    return tuple(map(rational, value))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def primitive(row):
    """Clear a common Gaussian scalar exactly. Orient the first nonzero entry on the positive real axis."""
    a, b = next((x for x in row if x != ZERO), ZERO)
    if a == b == 0:
        return row
    if b == 0:
        v = row
    else:
        v = [mul(x, (a, -b)) for x in row]
    u = gcd(*(t for x in v for t in x))
    if b == 0 and a < 0:
        u = -u
    return [(s//u, t//u) for s, t in v]


def read(data):
    obj = json.loads(data, object_pairs_hook=unique)
    require(type(obj) is dict and set(obj) in ({"columns"}, {"rows"}), "expected columns or rows")
    if "columns" in obj:
        raw = obj["columns"]
        require(type(raw) is list and raw, "supply at least one column")
        cols = []
        for v in raw:
            require(type(v) is dict and all(re.fullmatch("[01]{7}", k) for k in v),
                    "use seven-bit labels")
            row = [0]*128
            for w, x in v.items():
                row[int(w, 2)] = x
            cols.append(row)
    else:
        rows = obj["rows"]
        require(type(rows) is list and len(rows) == 128 and all(type(x) is list for x in rows)
                and len({len(x) for x in rows}) == 1 and rows[0], "expected 128 equally long nonempty rows")
        cols = zip(*rows)
    answer = []
    for col in cols:
        v = [number(x) for x in col]
        d = lcm(*(a.denominator for x in v for a in x))
        row = primitive([(int(a*d), int(b*d)) for a, b in v])
        require(any(x != ZERO for x in row), "zero column")
        answer.append(row)
    return answer


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(t, x):
    return t*x[0], t*x[1]


def theta(v):
    # Y^7 on the conjugated input. Each word is sent to its bit complement.
    return [times(2*(i.bit_count() % 2)-1, (v[i][1], v[i][0]))
            for i in range(128)][::-1]


def partner(v):
    # Coordinates in a basis b, theta(b), ...
    return [times(1 if i % 2 else -1, (a, -b))
            for i in range(len(v)) for a, b in [v[i ^ 1]]]


def basis(rows, limit=None):
    """Echelon basis and indices of original independent rows over the Gaussian rationals."""
    B = {}
    src = []
    for k, v in enumerate(rows):
        while True:
            j = next((i for i, x in enumerate(v) if x != ZERO), None)
            if j is None:
                break
            if j not in B:
                B[j] = primitive(v)
                src.append(k)
                break
            a, b = B[j][j], v[j]
            v = primitive([sub(times(a[0], x), mul(b, y)) for x, y in zip(v, B[j])])
        if limit and len(B) >= limit:
            break
    return B, src


def ker(rows, n):
    B, _ = basis(rows)
    result = []
    for h in range(n):
        if h in B:
            continue
        v = [ZERO]*n
        v[h] = ONE
        for i in sorted(B, reverse=True):
            r = B[i]
            d = ZERO
            for j in range(i+1, n):
                if v[j] != ZERO and r[j] != ZERO:
                    d = sub(d, mul(v[j], r[j]))
            if d != ZERO:
                v = [times(r[i][0], x) for x in v]
                v[i] = d
                v = primitive(v)
        result.append(primitive(v))
    return result


def spinbasis(cols, spin, cap=22):
    pairlist = [v for b in cols for v in [b, spin(b)]]
    _, src = basis(pairlist, cap)
    require(all(j % 2 == i % 2 for i, j in enumerate(src)), "broken spin pair")
    return [pairlist[j] for j in src]


def combine(x, cols):
    y = [ZERO]*len(cols[0])
    for t, v in zip(x, cols):
        if t != ZERO:
            y = [add(a, mul(t, b)) for a, b in zip(y, v)]
    return y


def dot(x, y):
    a, b = 0, 0
    for (p, q), (r, s) in zip(x, y):
        a += p*r-q*s
        b += p*s+q*r
    return a, b


def labels(w):
    for sites in combinations(range(7), w):
        for axes in product('XYZ', repeat=w):
            label = ['I']*7
            for i, a in zip(sites, axes):
                label[i] = a
            yield ''.join(label)


EVEN = list(labels(0))+list(labels(2))
SINGLE = list(labels(1))


def applied(v, key):
    flip, sign = (sum(1 << i for i, a in enumerate(key[::-1]) if a in axes)
                  for axes in ('XY', 'YZ'))
    k = key.count('Y')
    out = [ZERO]*128
    for i, (r, s) in enumerate(v):
        if k % 2:
            r, s = -s, r
        out[i ^ flip] = (-r, -s) if ((i & sign).bit_count()+k//2) % 2 else (r, s)
    return out


def compress(X):
    """Upper triangles of X^t J E X, in identity then lexicographic site and axis order."""
    rows = []
    left = [[(r, -s) for r, s in theta(v)] for v in X]
    pairs = list(combinations(range(len(X)), 2))
    for key in EVEN:
        right = [applied(v, key) for v in X]
        rows.append([dot(left[i], right[j]) for i, j in pairs])
    return rows


def matrix(row, m):
    a = [[ZERO]*m for _ in range(m)]
    for z, (i, j) in zip(row, combinations(range(m), 2)):
        a[i][j] = z
        a[j][i] = times(-1, z)
    return a


def modular(rows, target):
    """Use i -> 256 in the field of 65537 elements. Only a lower rank is inferred."""
    prime = 65537
    table = {}
    for k, row in enumerate(rows):
        v = [(a+256*b) % prime for a, b in row]
        for i, t in enumerate(v):
            if not t:
                continue
            if i not in table:
                a = pow(t, -1, prime)
                table[i] = [(x*a) % prime for x in v]
                break
            w = table[i]
            for j in range(i, len(v)):
                v[j] = (v[j]-t*w[j]) % prime
        if len(table) >= target:
            break
    return len(table)


def probes(index, m):
    return [[(c % 13-6, 0) for c in sha256(bytes([index, j])).digest()[:m]]
            for j in range(4)]


def compact(B, m):
    # Taking two annihilators retains the subspace and removes large common factors.
    return ker(ker(B, m), m)


def stable(N, index):
    m, k = len(N[0]), len(N)
    a, b, c, d = probes(index, m)

    def evaluate(p, q):
        return [[dot(x, row) for x in (p, q) for row in A] for A in N]

    T, U = evaluate(a, b), evaluate(c, d)
    if len(basis(T)[0]) != k:
        return None
    W = [[(int(i == j), 0) for j in range(k)] for i in range(k)]
    dims = [k]
    while W:
        # Preimage of T(W) under U restricted to W. Injectivity makes the lift unique.
        test = [combine(x, U) for x in W]+[combine(x, T) for x in W]
        solutions = ker(zip(*test), len(test))
        if len(solutions) == len(W):
            break
        W = compact([primitive(combine(z[:len(W)], W)) for z in solutions], k)
        dims.append(len(W))
    if not W:
        return dims, []
    H = spinbasis(compact([combine(x, col) for x in W for col in zip(*N)], m), partner)
    return dims, H


def intersect(B, C):
    m = len(B[0])
    return spinbasis(ker(ker(B, m)+ker(C, m), m), partner)


def pencil(X, N, R, out):
    # No probability statement. A recorded chain proves only what its exact ranks imply.
    out['chains'] = []
    for j in range(3):
        step = stable(N, j)
        if step is None:
            out['chains'].append('singular')
            continue
        dims, S = step
        R = intersect(R, S) if S else []
        out['chains'].append([dims, len(S), len(R)])
        if dims[-1] < 4 or len(R) < 6:
            return None, 'pencil'
        if len(R) == 6:
            out['reduction'] = 'pencil'
            return [combine(v, X) for v in R], 'found'
    return None


def recovered(X, rows, proof):
    """Find a compulsory six-space or distinguish an inconclusive larger space."""
    m = len(X)
    size = m*(m-1)//2
    rank = modular(rows, size-7)
    if rank > size-8:
        proof['rank_lower'] = size-7
        return None, 'rank'
    space = ker(rows, size)
    k = len(space)
    proof['nullity'] = k
    if k < 8:
        return None, 'dimension'
    N = [matrix(v, m) for v in space]
    R = spinbasis([v for A in N for v in A], partner)
    proof['support'] = len(R)
    if len(R) < 6:
        return None, 'support'
    if len(R) == 6:
        proof['reduction'] = 'support'
        return [combine(v, X) for v in R], 'found'
    if 11 <= k <= 2*m-3:
        result = pencil(X, N, R, proof)
        if result:
            return result
    if k > 12:
        return None, 'open'

    def contraction(u):
        # u is an integer covector.
        images = [[dot(v, u) for v in A] for A in N]
        dirs = ker(zip(*images), k)
        return spinbasis([v for x in dirs for v in matrix(combine(x, space), m)], partner)

    def test(S, sample):
        if len(S) != 6:
            return
        # k(S) = 15 minus the rank of the restricted alternating forms.
        B = [combine(v, X) for v in S]
        if len(basis(compress(B), 8)[0]) <= 7:
            proof.update(reduction='contraction', sample=sample)
            return B

    for i, j in combinations_with_replacement(range(m), 2):
        u = [(int(a in (i, j)), 0) for a in range(m)]
        S = contraction(u)
        ans = test(S, [i, j])
        if ans:
            return ans, 'found'
        if len(S) == 4:
            h = next(t for t in range(m) if any(s[t] != ZERO for s in S))
            for coeff in [1, 2, 3]:
                w = u.copy()
                w[h] = add(w[h], (coeff, 0))
                ans = test(spinbasis(S+contraction(w), partner), [i, j, h, coeff])
                if ans:
                    return ans, 'found'
    return None, 'exhausted' if k <= 10 else 'open'


def matchings(points):
    if not points:
        yield 1, ()
        return
    edge = list(combinations(range(6), 2))
    for j in range(1, len(points)):
        i = edge.index((points[0], points[j]))
        for s, rest in matchings(points[1:j]+points[j+1:]):
            yield s if j % 2 else -s, (i,)+rest


TERMS = tuple((s, seq) for s, edges in matchings(list(range(6)))
              for seq in permutations(edges))


def pf(a, b, c):
    # Six times the polarized Pfaffian of alternating 6 by 6 matrices.
    v = ZERO
    for sign, (i, j, k) in TERMS:
        if a[i] != ZERO and b[j] != ZERO and c[k] != ZERO:
            v = add(v, times(sign, mul(mul(a[i], b[j]), c[k])))
    require(v[1] == 0, "Pfaffian outside real spin coordinates")
    return v[0]


def coordinates(rows, src):
    w = [rows[i] for i in src]
    for row in rows:
        col, = ker(zip(*(w+[row])), len(src)+1)
        require(all(y == 0 for x, y in col) and col[-1][0], "real coordinates")
        yield [Fraction(-x, col[-1][0]) for x, y in col[:-1]]


def product_matrix(A, B):
    return [[sum(x*y for x, y in zip(a, b)) for b in zip(*B)] for a in A]


def trace_pair(A, B):
    return sum(x*y for a, b in zip(A, B) for x, y in zip(a, b))


def scalars(rows, src):
    # Compress the index sums to at most seven independent directions.
    data = list(coordinates(rows, src))
    denom = lcm(*(x.denominator for v in data for x in v))
    D = [[int(x*denom) for x in v] for v in data]
    weights = [[x*(3 if i == 0 else 1) for x in v] for i, v in enumerate(D)]
    C = product_matrix(list(zip(*weights)), D)
    R = range(len(src))
    T = [[[0 for _ in R] for _ in R] for _ in R]
    for i, j, k in combinations_with_replacement(R, 3):
        v = pf(rows[src[i]], rows[src[j]], rows[src[k]])
        for a, b, c in permutations((i, j, k)):
            T[a][b][c] = v
    inner = [product_matrix(product_matrix(C, t), C) for t in T]
    M = [[trace_pair(t, q) for t in T] for q in inner]
    h = [trace_pair(t, M) for t in inner]
    values = [sum(x*y for x, y in zip(h, v)) for v in D]
    if values[0]:
        return [Fraction(a, values[0]) for a in values]


def reconstruct(X, rows, r, proof):
    # Center in the supplied basis. Use one denominator, also for sums of two forms.
    denom = lcm(*(x.denominator for x in r))
    forms = {}
    L = []
    for j, (row, t) in enumerate(zip(rows, r)):
        v = [sub(times(denom, y), times(int(t*denom), x)) for x, y in zip(rows[0], row)]
        if not any(x != ZERO for x in v):
            continue
        a = matrix(v, 6)
        K = ker(a, 6)
        if len(K) != 2:
            proof['obstruction'] = EVEN[j]
            return None
        if len(L) < 6 and len(basis(L+K)[0]) == len(L)+2:
            forms[j] = a
            L.extend(K)
    proof['pivots'] = [EVEN[j] for j in forms]
    if len(L) < 6:
        return None
    A, B, C = forms.values()
    V = [L[0]]
    for t, F in enumerate((B, C), 1):
        G = [[add(v, w) for v, w in zip(x, y)] for x, y in zip(A, F)]
        K = L[2*t:2*t+2]
        graph = ker(G, 6)
        if (len(graph) != 2 or len(basis(graph+L[:2])[0]) != 4 or
                len(basis(graph+K)[0]) != 4 or len(basis(graph+K+L[:2])[0]) != 4):
            return None
        system = [[dot(a, v) for v in [V[0]]+K] for a in G]
        u, = ker(system, 3)
        require(u[0][0] and not u[0][1], "graph normalization")
        V = [[times(u[0][0], z) for z in v] for v in V]+[combine(u[1:], K)]
    # A single common scaling preserves all three kernel identifications.
    flat = primitive(sum([combine(v, X) for v in V], []))
    return [flat[j:j+128] for j in range(0, 384, 128)]


def parts(frame, key, even):
    # The coordinates of the sphere are 2 Re(a* c), 2 Im(a* c), |a|^2-|c|^2.
    right = [applied(v, key) for v in frame]
    result = []
    for v in frame:
        x = [(a, -b) for a, b in v]
        y = [(a, -b) for a, b in theta(v)]
        for w in right:
            A, B = dot(x, w), dot(y, w)
            result.append((A[0], (B[1], -B[0], A[1])) if even else
                          (A[1], (B[0], B[1], A[0])))
    return list(zip(*result))


def directions(equations):
    return [[x for x, y in v] for v in ker(([(x, 0) for x in r] for r in equations), 3)]


def linear(v, x):
    return sum(a*b for a, b in zip(v, x))


def decode(frame, r, proof):
    G, omega = parts(frame, EVEN[0], True)
    tr = sum(G[::4])
    require(tr > 0, "empty frame")
    equations = []
    for key, t in zip(EVEN[1:], r[1:]):
        A, f = parts(frame, key, True)
        a, b = t.numerator, t.denominator
        if any(b*x != a*y for x, y in zip(A, G)):
            proof['obstruction'] = key
            return
        equations.extend([b*x-a*y for x, y in zip(v, w)] for v, w in zip(f, omega))
    U = directions(equations)
    if not U:
        return
    require(len(U) in (1, 2) and (len(U) == 2) == (proof['span'] == 4),
            "pair dimension")
    if len(U) == 2:
        require(all(linear(w, v) == 0 for w in omega for v in U), "circle Gram")
    proof['pair_axes'] = U
    failed = []
    for key in SINGLE:
        B, D = parts(frame, key, False)
        mean = list(map(sum, zip(*D[::4])))
        rows = [[tr*x-g*y for x, y in zip(w, mean)] for g, w in zip(G, D)]
        n = U[0]
        ok = (all(b == 0 for b in B) if len(U) == 2 else
              all(tr*linear(n, n)*b == linear(mean, n)*linear(z, n)
                  for b, z in zip(B, omega)))
        if not ok:
            rows = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        if any(linear(w, a) != 0 for w in rows for a in U):
            failed.append(key)
        equations.extend(rows)
    proof['failed_somewhere'] = failed
    proof['full_axes'] = directions(equations)
    return True


def original(cols, frame, out):
    """Which points on the sphere already lie in the supplied span before spin closure?"""
    selected = [cols[i] for i in basis(cols)[1]]
    ray = None
    empty = {'pairs': 'none', 'full': 'none'}
    for v in frame:
        A = ker(zip(*(selected+[v, theta(v)])), len(selected)+2)
        if not A:
            return empty
        if len(A) == 1:
            direction = primitive(A[0][-2:])
            if ray is not None and ray != direction:
                return empty
            ray = direction
    if ray is None:
        return {'pairs': out['pairs'], 'full': out['full']}
    (a, b), (c, d) = ray
    w = [2*(a*c+b*d), 2*(a*d-b*c), a*a+b*b-c*c-d*d]
    u = gcd(*w)
    point = [x//u for x in w]

    def kind(rows):
        return 'one' if len(directions(rows+[point])) == 3-len(rows) else 'none'

    result = {'pairs': kind(out['pair_axes']), 'full': kind(out['full_axes'])}
    if result['pairs'] == 'one':
        result['point'] = point
    return result


def certificate(data):
    cols = read(data)
    X = spinbasis(cols, theta)
    out = {'format': 'spaces-1', 'input_sha256': sha256(data).hexdigest(),
           'spin_dimension': len(X)}

    def finish(reason, pairs='none', full='none'):
        out.update(reason=reason, pairs=pairs, full=full)
        if reason == 'sphere':
            out['original'] = original(cols, frame, out)
        return out

    if len(X) < 6:
        return finish('too_small')
    if len(X) >= 22:
        out['spin_dimension'] = 'at_least_22'
        return finish('large', 'unknown', 'unknown')
    rows = compress(X)
    if len(X) > 6:
        X, result = recovered(X, rows, out)
        if result == 'open':
            return finish(result, 'unknown', 'unknown')
        if X is None:
            return finish(result)
        rows = compress(X)
    rank = modular(rows, 8)
    if rank >= 8:
        out['rank_lower'] = 8
        return finish('rank')
    _, src = basis(rows)
    out['span'] = len(src)
    if not 4 <= len(src) <= 7:
        return finish('span')
    r = scalars(rows, src)
    if r is None:
        return finish('cubic')
    out['pair_means'] = {e: str(a) for e, a in zip(EVEN[1:], r[1:]) if a}
    frame = reconstruct(X, rows, r, out)
    if not frame:
        return finish('kernels')
    # Keep the entire three-column chart, including when the final linear test fails.
    out['frame'] = [{format(i, '07b'): list(z) for i, z in enumerate(v) if z != ZERO}
                      for v in frame]
    if not decode(frame, r, out):
        return finish('pair_equations')
    kinds = ['none', 'two', 'circle']
    return finish('sphere', kinds[len(out['pair_axes'])], kinds[len(out['full_axes'])])


def explain(d):
    dim = d['spin_dimension']
    print("Complex dimension after spin reversal", 'at least 22' if dim == 'at_least_22' else dim)
    if 'nullity' in d:
        print("Independent bivectors invisible to the identity and pairs", d['nullity'])
    if 'chains' in d:
        for chain in d['chains']:
            if chain != 'singular':
                print("Two-probe dimensions", " → ".join(map(str, chain[0])))
    if 'reduction' in d:
        print("All possible codes must lie in the recovered six-dimensional space.")
    if 'rank_lower' in d:
        print("The measured rank is at least", d['rank_lower'])
    if 'span' in d:
        print("Dimension of the identity and pair forms in six dimensions", d['span'])
    labels = {'unknown': 'inconclusive', 'none': 'no qutrit',
              'circle': 'a circle of qutrits', 'two': 'two qutrits related by spin reversal'}
    print("After the 189 pair tests,", labels[d['pairs']]+'.')
    if d['pairs'] in ('circle', 'two'):
        if d['failed_somewhere']:
            print("Single-site tests failing somewhere in this family", *d['failed_somewhere'])
        print("After all 210 tests,", labels[d['full']]+'.')
        labels['one'] = 'one qutrit'
        smaller = d['original']
        print("Within the original input span,", labels[smaller['pairs']],
              "after pairs and", labels[smaller['full']], "after all tests.")
        print("Use --json for the exact amplitude chart and parameter subspaces.")
    else:
        print("Stopping test", d['reason'])
    print("The search region is the input span together with its spin reversal.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', help='columns or rows in JSON, or - for standard input')
    p.add_argument('--json', action='store_true', help='emit an exact record for independent checking')
    a = p.parse_args()
    try:
        record = certificate(sys.stdin.buffer.read() if a.input == '-' else Path(a.input).read_bytes())
        if a.json:
            print(json.dumps(record, sort_keys=True, separators=(',', ':')))
        else:
            explain(record)
    except (ValueError, OSError, RecursionError, OverflowError) as e:
        p.error(str(e))
