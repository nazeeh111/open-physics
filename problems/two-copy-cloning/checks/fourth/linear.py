"""Exact matrix arithmetic for the coefficient calculator.

Private complex matrices are represented on two copies of a real space.
The real Frobenius scalar product is twice the complex one.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("base.py")))
red = base["red"]
F, ZERO, ONE = red["F"], red["ZERO"], red["ONE"]
require = red["require"]
EDGES = red["EDGES"]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def prod(a, b):
    c = transpose(b)
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in c] for row in a]


def plus(a, b, c=1):
    return [[x+c*y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def scale(a, c):
    return [[x*c for x in row] for row in a]


def times_i(x):
    h = len(x)//2
    return scale(x[h:], -1)+x[:h]


def comm(a, b):
    return scale(times_i(plus(prod(a, b), prod(b, a), -1)), Q(-1, 2))


def inner(a, b):
    return sum(x*y for u, v in zip(a, b, strict=True) for x, y in zip(u, v, strict=True))/2


def diag(a):
    return sum(row[i] for i, row in enumerate(a))


def number(n):
    if type(n) is int or isinstance(n, str):
        return Q(n)
    raise ValueError("use integers or quoted rationals for exact entries")


def entry(v):
    if isinstance(v, list):
        x, y = v
        return number(x), number(y)
    return number(v), Q(0)


def matrix(a):
    require(isinstance(a, list) and a, "nonempty square matrix")
    require(all(isinstance(r, list) and len(r) == len(a) for r in a), "matrix shape")
    vals = [[entry(x) for x in r] for r in a]
    u = [[x for x, _ in row] for row in vals]
    v = [[y for _, y in row] for row in vals]
    ans = [x+y for x,y in zip(u, scale(v, -1))]+[x+y for x,y in zip(v,u)]
    require(ans == transpose(ans), "angles must be Hermitian")
    return ans


def read_angles(data):
    require(isinstance(data, list) and len(data) == 5, "expected a list of five angles")
    named = {"X": [[0, 1], [1, 0]], "Y": [[0, [0, -1]], [[0, 1], 0]],
             "Z": [[1, 0], [0, -1]]}
    angles = [matrix(named[x] if isinstance(x, str) else x) if x is not None else None
              for x in data]
    n = next((len(a) for a in angles if a is not None), 2)
    require(all(a is None or len(a) == n for a in angles), "different private sizes")
    return [a if a is not None else scale(eye(n), 0) for a in angles]


def basis(m):
    # The last diagonal coordinate is fixed to remove scalar translates.
    for i in range(m):
        for j in range(i, m):
            if i == j == m-1:
                continue
            a = [[0]*m for _ in range(m)]
            a[i][j] = a[j][i] = 1
            yield matrix(a)
            if i != j:
                a[i][j], a[j][i] = [0, 1], [0, -1]
                yield matrix(a)


def commutant(mixed, m):
    """A rational Hermitian basis using the five commutators as linear equations."""
    cols = list(basis(m))
    equations = {}
    for j, col in enumerate(mixed):
        for a, mat in enumerate(col):
            for u, row in enumerate(mat):
                for v, x in enumerate(row):
                    if x:
                        equations.setdefault((a, u, v), {})[j] = coefficient(x)
    null, piv = red["lib"]["null"](equations.values(), len(cols), with_pivots=True)
    space = [eye(2*m)]
    for vec in null:
        r = scale(eye(2*m), 0)
        for j, x in vec.items():
            require(x.b == x.c == 0, "rational kernel")
            r = plus(r, cols[j], Q(x.a, x.d))
        space.append(r)
    return space, [mixed[i] for i in sorted(piv)]


def parts(h):
    fixed = [comm(h[i-1], h[j-1]) for i, j in EDGES[5:]]
    c = dict(zip(EDGES[5:], fixed))
    n = plus(plus(c[1, 5], c[2, 4]), times_i(plus(c[1, 4], c[2, 5], -1)))
    return fixed, n


def variables(h, fixed):
    m = len(h[0])//2
    mixed = [[comm(x, y) for y in h] for x in basis(m)]
    space, rows = commutant(mixed, m)
    # R controls [R,H_a]. X runs over the full Hermitian commutant.
    # Multiplication of C_ab by X leaves the resulting matrices Hermitian.
    cols = [[(i, x) for i, x in enumerate(row) if any(map(any, x))] for row in rows]
    for z in space:
        require(all(prod(z, y) == prod(y, z) for y in h), "commutant")
        cols.append([(j, prod(z, y)) for j, y in enumerate(fixed, 5) if any(map(any, y))])
    return space, cols


def coefficient(c):
    return F(c.numerator, 0, 0, c.denominator)


def relaxed(cols, size, weights):
    """Eliminate R. Return the quadratic form on the commutant."""
    n = len(cols)-size
    rows = [{} for _ in cols]
    for a, va in enumerate(cols):
        for b in range(a, len(cols)):
            u = ZERO
            for i, x in va:
                for j, y in cols[b]:
                    if weights[i][j] != ZERO:
                        u += weights[i][j]*coefficient(inner(x, y))
            if u != ZERO:
                rows[a][b] = u
    # The chosen columns exclude the full commuting kernel.
    for i in range(n):
        pivot = rows[i].pop(i, ZERO)
        require(pivot != ZERO, "dependent commutator columns")
        inv = pivot.inverse()
        js = sorted(rows[i])
        for k, j in enumerate(js):
            c = -inv*rows[i][j]
            for b in js[k:]:
                red["add"](rows[j], b, c*rows[i][b])
    return [[red["matrix_entry"](rows, i+n, j+n) for j in range(size)] for i in range(size)]


def enclose(a, bits=136):
    # Reduce first, then enclose the fixed cubic root at enough precision
    # for an absolute error below 2^-bits, even when cancellation is large.
    size = max(abs(a.b).bit_length(), abs(a.c).bit_length())
    places = bits+max(0, size-a.d.bit_length())+8
    scale = 1 << places
    lo, hi = red["lib"]["field"]["bracket"](scale)
    v = Q(a.a, a.d)
    x = sorted((Q(a.b*t, a.d*scale) for t in (lo, hi)))
    y = sorted((Q(a.c*t*t, a.d*scale**2) for t in (lo, hi)))
    return v+x[0]+y[0], v+x[1]+y[1]


def sign(a):
    try:
        return a.sign()
    except ArithmeticError:
        # A rational input can be much closer to the root than the
        # initial 180 decimal places distinguish.
        pass
    bits = 256
    while True:
        lo, hi = enclose(a, bits)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        bits *= 2


def positive(mat):
    """Strict positivity in the cubic field, with adaptive root isolation."""
    d = [row[:] for row in mat]
    for i in range(len(d)):
        if sign(d[i][i]) <= 0:
            return False
        inv = d[i][i].inverse()
        for j in range(i+1, len(d)):
            b = d[i][j]*inv
            for k in range(j, len(d)):
                d[j][k] -= b*d[i][k]
    return True


def pairing(space, op=None):
    columns = space if op is None else [prod(op, z) for z in space]
    return [[coefficient(inner(a, b)) for b in columns] for a in space]


def least_cost(a, gram, error=Q(0)):
    # The true value is nonnegative and differs from the least quotient
    # of a by at most error, always in the same direction.
    require(a == transpose(a), "symmetric quotient")
    if len(a) == 1:
        lo, hi = enclose(a[0][0]/gram[0][0])
    elif not positive(a):
        lo = hi = Q(0)
    else:
        lo = Q(0)
        trial = enclose(a[0][0]/gram[0][0])[1]
        hi = Q(-((-trial)//1))
        while (hi-lo)*(1 << 80) > 1:
            mid = (lo+hi)/2
            if positive(plus(a, gram, -coefficient(mid))):
                lo = mid
            else:
                hi = mid
    return max(Q(0), lo), max(Q(0), hi)+error
