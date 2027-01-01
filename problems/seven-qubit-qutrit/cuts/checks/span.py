"""Test proposed missing directions across all pairs and all 35 three-site cuts."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
import re
import runpy
import sys

SITES = range(7)
PAIRS = list(combinations(SITES, 2))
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


def eliminate(rows, width):
    """Return an echelon basis and the indices of the original generators retained."""
    base = {}
    keep = []
    for index, row in enumerate(rows):
        while True:
            j = next((i for i, x in enumerate(row) if x != ZERO), None)
            if j is None:
                break
            if j not in base:
                base[j] = primitive(row)
                keep.append(index)
                break
            ref = base[j]
            a, b = ref[j], row[j]
            row = primitive([sub(mul(a, x), mul(b, y)) for x, y in zip(row, ref)])
        if len(base) == width:
            break
    return base, keep


# A polynomial maps packed exponent vectors to Gaussian integers.
# Each variable uses six bits. In the last test the initial degree
# is at most four and at most three eliminations double it, giving 32.
def times(a, b):
    out = {}
    for k, x in a.items():
        for j, y in b.items():
            u, v = mul(x, y)
            r, s = out.get(k+j, ZERO)
            out[k+j] = (r+u, s+v)
    return {k: x for k, x in out.items() if x != ZERO}


def diff(a, b):
    out = dict(a)
    for i, x in b.items():
        val = sub(out.get(i, ZERO), x)
        if val == ZERO:
            out.pop(i, None)
        else:
            out[i] = val
    return out


def det(a, b, c, d):
    return diff(times(a, d), times(b, c))


def pivots(matrix, limit):
    """Rank up to limit over the field of rational functions. Preserve pivot indices."""
    base = {}
    chosen = []
    for i, row in enumerate(matrix):
        v = list(row)
        for j, w in base.items():
            if v[j]:
                v = [det(w[j], v[j], s, t) for t, s in zip(v, w)]
        j = next((j for j, entry in enumerate(v) if entry), None)
        if j is not None:
            base[j] = v
            chosen.append((i, j))
            if len(chosen) == limit:
                break
    return chosen


def flatten(f, side):
    mask = sum(1 << (6-i) for i in side)
    return [[f[i | j] for j in range(128) if not j & mask]
            for i in range(128) if i | mask == mask]


def quadrics(line):
    """The three coefficients of every one-site minor of x*u + y*v."""
    u, v = line
    for bit in range((len(u)-1).bit_length()):
        b = 1 << bit
        for i, j in combinations([t for t in range(len(u)) if not t & b], 2):
            a = det(u[i], u[j], u[i+b], u[j+b])
            c = det(v[i], v[j], v[i+b], v[j+b])
            middle = diff(det(u[i], u[j], v[i+b], v[j+b]),
                          det(v[j], v[i], u[j+b], u[i+b]))
            if a or middle or c:
                yield a, middle, c


def multiples(m, pivot):
    (a, i), (b, j) = pivot
    p = [[row[k] for row in m] for k in (i, j)]
    for u, v, w in quadrics(p):
        yield [u, v, w, {}]
        yield [{}, u, v, w]
    q = [[det(t[a], t[b], c, d) for c, d in zip(m[a], m[b])] for t in p]
    for u, v, w in quadrics(q):
        yield [u, v, w, {}]
        yield [{}, u, v, w]


def cut(f, side):
    m = flatten(f, side)
    pivot = pivots(m, 3)
    if len(pivot) == 1:
        return 'rank_one'
    if len(pivot) == 2 and len(pivots(multiples(m, pivot), 4)) < 4:
        return 'product_lines'
    return None


def variables(basis):
    return [{1 << (6*j): x for j, x in enumerate(row) if x != ZERO}
            for row in zip(*basis)]


def point(basis):
    # A single exact specialization can disprove an identity. Its success
    # never certifies a whole span, except in dimension one by homogeneity.
    out = []
    for row in zip(*basis):
        a, b = (sum((j+1)*x for j, x in enumerate(col)) for col in zip(*row))
        out.append({0: (a, b)} if a or b else {})
    return out


def certificate(data):
    columns = read(data)
    _, keep = eliminate(columns, 128)
    basis = [columns[j] for j in keep]
    info = {'format': 'cuts-1', 'input_sha256': sha256(data).hexdigest(),
            'dimension': len(basis), 'status': 'excluded'}
    sample = point(basis)
    general = variables(basis) if len(basis) > 1 else sample
    full = any(len(pivots(flatten(sample, pair), 4)) == 4 for pair in PAIRS)
    if not full and not any(len(pivots(flatten(general, pair), 4)) == 4 for pair in PAIRS):
        return dict(info, reason='all_pairs_singular')
    for side in combinations(SITES, 3):
        reason = cut(sample, side)
        if reason and sample is not general:
            reason = cut(general, side)
        if reason:
            return dict(info, reason=reason, sites=list(side))
    return dict(info, status='inconclusive', reason='tests_passed')


def describe(cert):
    print('Complex dimension', cert['dimension'])
    if cert['status'] == 'inconclusive':
        print('Inconclusive. The tests cannot exclude this entire span.')
        print('This does not establish membership or construct an encoder.')
        return
    print('Every nonzero vector in this span is excluded from the pair kernel.')
    if cert['reason'] == 'all_pairs_singular':
        print('All 21 pair ranks stay below four throughout the span.')
    else:
        print('The selected three sites are', cert['sites'], '(numbered from 0 at the left).')
        if cert['reason'] == 'rank_one':
            print('Every nonzero member factors across this cut.')
        else:
            print('Every member has rank at most two across this cut.')
            print('At rank two the product-line condition holds. The lines may vary.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON file or - for standard input')
    ap.add_argument('--verify', action='store_true', help='check the result using audit/span.py')
    ap.add_argument('--explain', action='store_true', help='write an explanation in place of JSON')
    args = ap.parse_args()
    try:
        data = sys.stdin.buffer.read() if args.input == '-' else Path(args.input).read_bytes()
        result = certificate(data)
        encoded = json.dumps(result, indent=2)
        if args.verify:
            f = Path(__file__).resolve().parents[1]/'audit'/'span.py'
            runpy.run_path(str(f))['verify'](data, encoded.encode())
            print('Independent verification passed.', file=sys.stderr)
        if args.explain:
            describe(result)
        else:
            print(encoded)
    except (ValueError, OSError) as exc:
        ap.error(str(exc))


if __name__ == '__main__':
    main()
