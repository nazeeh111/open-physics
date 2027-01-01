"""Three exact linear cuts for qutrits in seven-qubit spaces. Python 3.10+."""
import argparse
from array import array
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from math import lcm
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
BASE = runpy.run_path(str(ROOT / 'spaces' / 'checks' / 'solve.py'))
P = 65537
ZERO = (0, 0)
ONE = (1, 0)
LIMIT = 18
CUBIC_LIMIT = 440


def check(ok, message):
    if not ok:
        raise ValueError(message)


def residue(z):
    return (z[0]+256*z[1]) % P


def dense(z, n):
    buf = array('Q')
    buf.frombytes(z.to_bytes(8*n, sys.byteorder))
    return buf if sys.byteorder == 'little' else buf[::-1]


def pack(row):
    a = array('Q', (x % P for x in row))
    if sys.byteorder == 'big':
        a.reverse()
    return int.from_bytes(a.tobytes(), sys.byteorder)


def echelon(rows, n):
    """Row reduction with 64-bit lanes. Each lane sums at most n+1 products."""
    check(0 <= n < 2**28 and array('Q').itemsize == 8, 'matrix width')
    pivots = {}
    for w in rows:
        z = pack(w)
        j = 0
        while j < n:
            a = (z & (2**64-1)) % P
            if a:
                if j not in pivots:
                    scale = pow(a, -1, P)
                    pivots[j] = pack(x*scale for x in dense(z, n-j))
                    break
                z += (P-a)*pivots[j]
            z >>= 64
            j += 1
        if len(pivots) == n:
            break
    return {i: list(dense(v, n-i)) for i, v in pivots.items()}


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % P


def null(rows, n):
    table = echelon(rows, n)
    result = []
    for j in range(n):
        if j in table:
            continue
        z = [0]*n
        z[j] = 1
        for i in sorted(table, reverse=True):
            z[i] = (-dot(table[i], z[i:])) % P
        result.append(z)
    return result


def row_basis(rows, n):
    """Reduced row echelon form, with zero rows removed."""
    W = echelon(rows, n)
    B = {}
    for j in sorted(W, reverse=True):
        r = [0]*j+W[j]
        for i, v in B.items():
            if r[i]:
                r = [(a-r[i]*b) % P for a, b in zip(r, v)]
        B[j] = r
    return [B[i] for i in sorted(B)]


def skew(z, m):
    A = [[0]*m for _ in range(m)]
    for x, (i, j) in zip(z, combinations(range(m), 2)):
        A[i][j] = x
        A[j][i] = -x % P
    return A


def symmetric(z, n):
    M = [[0]*n for _ in range(n)]
    for value, (i, j) in zip(z, combinations_with_replacement(range(n), 2)):
        M[i][j] = M[j][i] = value
    return M


def cuts(m, index):
    # Integer coefficients on the fixed upper triangle. No change of ambient basis modulo P.
    n = m*(m-1)//2
    for j in range(3):
        raw = b''.join(sha256(bytes((index, j, k))).digest() for k in range((n+31)//32))
        yield [c % 13-6 for c in raw[:n]]


def quadrics(B, m):
    pairs = list(combinations_with_replacement(range(len(B)), 2))

    def pl(A, C):
        return A[a][b]*C[c][d]-A[a][c]*C[b][d]+A[a][d]*C[b][c]

    for a, b, c, d in combinations(range(m), 4):
        yield [pl(B[i], B[j])+(pl(B[j], B[i]) if i != j else 0) for i, j in pairs]


def quadratic_kernel(B, m):
    n = len(B)
    return [symmetric(z, n) for z in null(quadrics(B, m), n*(n+1)//2)]


def cubic_kernel(S, n):
    """Represent a cubic by n quadratic slices. Impose exchange of the first two slots."""
    h = len(S)

    def equations():
        entries = [[[A[i][j] for A in S] for j in range(n)] for i in range(n)]
        for i, j in combinations(range(n), 2):
            for t in range(n):
                row = [0]*(n*h)
                row[i*h:i*h+h] = entries[j][t]
                row[j*h:j*h+h] = [-x for x in entries[i][t]]
                yield row

    return [[z[i*h:(i+1)*h] for i in range(n)] for z in null(equations(), h*n)]


def physical(B, S, cubics=None):
    n = len(B)
    if cubics is None:
        slots = [r for A in S for r in A]
    else:
        # The contractions of the cubic in one slot give a list of quadrics.
        R = row_basis((v for cube in cubics for v in cube), len(S))
        slots = ([dot(v, c) for c in zip(*rows)] for rows in zip(*S) for v in R)
    F = row_basis(slots, n)
    m = len(B[0])
    rows = ([dot(v, c) for c in zip(*chunk)] for chunk in zip(*B) for v in F)
    return len(F), row_basis(rows, m)


def lift(v):
    """Guess a small Gaussian rational representative. Never a proof of containment."""
    def one(x):
        def option(d):
            a = x*d % P
            a = a-P if 2*a > P else a
            y = (a+128)//256
            r = a-256*y
            return (r*r+y*y+d*d, Fraction(r, d), Fraction(y, d))
        return min(option(d) for d in range(1, 17))[1:]
    pairs = list(map(one, v))
    common = lcm(*(c.denominator for t in pairs for c in t))
    return [(int(a*common), int(b*common)) for a, b in pairs]


def region(X, hints):
    N = BASE['spinbasis'](list(map(lift, hints)), BASE['partner'])
    if len(N) != 6:
        return None
    # Public witness specifies three directions, the other three are spin partners.
    coeff = N[::2]
    raw = [BASE['combine'](v, X) for v in coeff]
    sample = json.dumps(dict(rows=list(zip(*raw))), separators=(',', ':')).encode()
    inner = BASE['certificate'](sample)
    if inner['pairs'] not in ('circle', 'two'):
        return None
    return dict(columns=coeff, test=inner)


def odd_forms(X):
    m = len(X)
    bra = [[(a, -b) for a, b in BASE['theta'](v)] for v in X]
    for label in BASE['SINGLE']:
        E = [BASE['applied'](v, label) for v in X]
        K = [[residue(BASE['dot'](u, v)) for v in E] for u in bra]
        check(K == list(map(list, zip(*K))) and len(K) == m, 'odd symmetry')
        yield K


def matmul(A, B):
    cols = list(zip(*B))
    return [[dot(x, y) for y in cols] for x in A]


def choose_axes(X):
    forms = list(odd_forms(X))
    selected = []
    rows = []
    # Try diagonal operators first. Keep at most seven independent restrictions.
    for a in (2, 0, 1):
        for i in range(a, 21, 3):
            v = sum(forms[i], [])
            if len(echelon(rows+[v], len(v))) > len(rows):
                rows.append(v)
                selected.append(i)
                if len(rows) == 7:
                    return forms, selected
    return forms, selected


def odd_test(X, B, S, D):
    """Use cubic traces on symmetric tensors. The six orders have the same contraction."""
    m, n = len(X), len(B)
    forms, choice = choose_axes(X)
    # For a fixed cubic d and fixed F,G first compute sum d_ijk B_i F B_j G B_k.
    # Stop when the upper bound is already below six.
    matrix = []
    groups = {}
    for a, b, c in combinations(choice, 3):
        groups.setdefault((a, b), []).append(c)

    for (a, b), third in groups.items():
        # Fixing i leaves a quadratic combination of the B_j G B_k.
        BG = [matmul(Y, forms[b]) for Y in B]
        left = [matmul(Y, forms[a]) for Y in B]
        qslots = []
        for q in S:
            parts = [matmul(M, [[dot(r, v) for v in zip(*rows)] for rows in zip(*B)])
                     for M, r in zip(BG, q)]
            qslots.append([[sum(t) % P for t in zip(*rows)] for rows in zip(*parts)])
        table = list(zip(*[sum(Q, []) for Q in qslots]))
        columns = []
        for d in D:
            data = [dot(r, z) for r in d for z in table]
            product_sum = [matmul(Y, [data[j:j+m] for j in range(i*m*m, (i+1)*m*m, m)])
                           for i, Y in enumerate(left)]
            columns.append([sum(v) % P for v in zip(*(sum(t, []) for t in product_sum))])
        for c in third:
            matrix.append([dot(z, sum(forms[c], [])) for z in columns])
        rank = len(echelon(matrix, len(D)))
        if len(D)-rank < 6:
            return choice, len(matrix), len(D)-rank
    return choice, len(matrix), len(D)-len(echelon(matrix, len(D)))


def slice_test(X, rows, index, want_odd=True):
    m = len(X)
    triangle = m*(m-1)//2
    K = null([*rows, *cuts(m, index)], triangle)
    n = len(K)
    out = {'index': index, 'after_cuts': n}
    if n < 5:
        return out, 'pair_exclusion'
    B = [skew(v, m) for v in K]
    S = quadratic_kernel(B, m)
    out['quadratic'] = len(S)
    if len(S) < 6:
        return out, 'pair_exclusion'

    def inspect(D=None):
        r, F = physical(B, S, D)
        out['support'] = [r, len(F)]
        if r > 5 or len(F) > 6:
            return 'pair_exclusion'
        hit = region(X, F)
        if hit is not None:
            out['witness'] = hit
            return 'recovered'

    if len(S) == 6:
        verdict = inspect()
        if verdict:
            return out, verdict
    if n*len(S) > CUBIC_LIMIT:
        return out, 'unresolved'
    D = cubic_kernel(S, n)
    out['cubic'] = len(D)
    if len(D) < 6:
        return out, 'pair_exclusion'
    if len(D) == 6:
        verdict = inspect(D)
        if verdict:
            return out, verdict
    if want_odd and len(D) <= 45:
        choice, count, bound = odd_test(X, B, S, D)
        out.update(axes=choice, triples=count, with_singles=bound)
        if bound < 6:
            return out, 'full_exclusion'
    return out, 'unresolved'


def solve(data, start=0, count=1, singles=True):
    check(type(start) is int and type(count) is int and 0 <= start < 256 and
          0 < count <= 256-start and type(singles) is bool, 'invalid search range')
    cols = BASE['read'](data)
    X = BASE['spinbasis'](cols, BASE['theta'])
    m = len(X)
    out = dict(format='three-cuts-1', input_sha256=sha256(data).hexdigest(),
               spin_dimension=m if m < 22 else 'at_least_22')
    if m <= 6:
        inner = BASE['certificate'](data)
        return dict(out, reason='six_or_less', pairs=inner['pairs'], full=inner['full'], test=inner)
    if m >= 22:
        return dict(out, reason='limit', pairs='unknown', full='unknown')
    n = m*(m-1)//2
    rows = [list(map(residue, row)) for row in BASE['compress'](X)]
    k = n-len(echelon(rows, n))
    out['kernel_upper'] = k
    if k < 8:
        return dict(out, reason='rank', pairs='none', full='none')
    if k <= 10:
        inner = BASE['certificate'](data)
        return dict(out, reason='small_kernel', pairs=inner['pairs'], full=inner['full'], test=inner)
    if k > LIMIT:
        return dict(out, reason='limit', pairs='unknown', full='unknown')
    out['steps'] = []
    out['singles'] = singles
    for index in range(start, start+count):
        step, verdict = slice_test(X, rows, index, singles)
        out['steps'].append(step)
        if verdict == 'pair_exclusion':
            return dict(out, reason=verdict, pairs='none', full='none')
        if verdict == 'full_exclusion':
            return dict(out, reason=verdict, pairs='unknown', full='none')
        if verdict == 'recovered':
            inner = step['witness']['test']
            # The smaller chart's own input span consists of the three witness columns.
            # Test the user's original columns separately.
            # Keep the relative scaling and phases of the actual frame.
            frame = [[tuple(v.get(format(i, '07b'), ZERO)) for i in range(128)]
                     for v in inner['frame']]
            return dict(out, reason=verdict, pairs=inner['pairs'], full=inner['full'],
                        original=BASE['original'](cols, frame, inner))
    return dict(out, reason='unresolved', pairs='unknown', full='unknown')


def explain(out):
    print('Spin closure dimension', out['spin_dimension'])
    if 'kernel_upper' in out:
        print('Upper bound on invisible directions', out['kernel_upper'])
    for item in out.get('steps', []):
        names = [('after_cuts', 'after cuts'), ('quadratic', 'quadratic'),
                 ('cubic', 'cubic'), ('with_singles', 'with single-site tests')]
        line = [label+' '+str(item[key]) for key, label in names if key in item]
        print('Trial', item['index'], '·', ' → '.join(line))
    print('Pair solutions', out['pairs'])
    print('Full solutions', out['full'])
    orig = out.get('original', out.get('test', {}).get('original'))
    if orig:
        print('In the original span', orig['pairs'], 'after pairs and',
              orig['full'], 'after all tests.')
    if out['full'] == 'unknown':
        print('Inconclusive in this search region.')
    print('The result covers only this span and its spin reversal.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', help='input in the spaces format, or - for standard input')
    p.add_argument('--start', type=int, default=0, help='first cut index, 0 to 255')
    p.add_argument('--count', type=int, default=1, help='number of successive cut triples')
    p.add_argument('--no-triples', action='store_true', help='skip optional single-site cubic tests')
    p.add_argument('--json', action='store_true', help='emit an independently checkable record')
    args = p.parse_args()
    if not (0 <= args.start < 256 and 0 < args.count <= 256-args.start):
        p.error('use at least one cut, with indices from 0 through 255')
    try:
        data = sys.stdin.buffer.read() if args.input == '-' else Path(args.input).read_bytes()
        result = solve(data, args.start, args.count, not args.no_triples)
        if args.json:
            print(json.dumps(result, sort_keys=True, separators=(',', ':')))
        else:
            explain(result)
    except (ValueError, OSError, RecursionError, OverflowError) as error:
        p.error(str(error))
