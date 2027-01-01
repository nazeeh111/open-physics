"""Exact weighted optimization for two players using controlled reflections.

A Gaussian integer is a pair of Python integers. The contraction rows are
stored sparsely. The small symmetric test uses only integers until the
final back substitution. A fast locator proposes witnesses separately.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(x):
    require(type(x) in (str, int) and 1 <= len(str(x)) <= 72,
            "use a short integer, rational or decimal")
    s = str(x)
    require(set(s) <= set("0123456789.+-/"), "invalid rational")
    return Q(s)


def integers(vals):
    d = lcm(*(x.denominator for x in vals))
    v = [int(x*d) for x in vals]
    g = gcd(*v)
    require(g > 0, "a nonzero vector is required")
    return [x//g for x in v]


def read_normal(values):
    require(len(values) in (3, 4), "give three or four normal coordinates")
    parts = []
    for z in values:
        require(type(z) in (str, int), "use an integer or an exact string for each coordinate")
        pair = str(z).split(",")
        require(len(pair) in (1, 2), "use real or real,imaginary for each coordinate")
        parts.extend([rational(pair[0]), rational(pair[1]) if len(pair) == 2 else Q(0)])
    z = integers(parts + [Q(0)]*(8-len(parts)))
    require(max(map(abs, z)).bit_length() <= 160, "normal is too large after clearing denominators")
    return list(zip(z[::2], z[1::2]))


def read_weights(values):
    require(len(values) == 4, "expected 00 01 10 11 weights")
    w = integers(list(map(rational, values)))
    require(min(w) >= 0 and max(w).bit_length() <= 48, "use smaller nonnegative weights")
    return w


def times(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def star(x):
    return x[0], -x[1]


def norm2(x):
    return x[0]**2+x[1]**2


class Subspace:
    """A basis for the negative eigenspace of a Hermitian unitary."""

    def __init__(self, entries):
        require(type(entries) is list and len(entries) <= 4, "use at most four spanning vectors")
        self.original = []
        self.orthogonal = []
        for row in entries:
            require(type(row) is list, "supply a list of vectors")
            v = read_normal(row)
            self.original.append(v)
            # Integer Gram-Schmidt. Clear the denominator of each projection.
            for w in self.orthogonal:
                size = sum(map(norm2, w))
                dot = [times(star(a), b) for a, b in zip(w, v)]
                coeff = sum(x for x, _ in dot), sum(y for _, y in dot)
                proj = [times(a, coeff) for a in w]
                u = [(size*x-r, size*y-s) for (x, y), (r, s) in zip(v, proj)]
                g = gcd(*(a for z in u for a in z))
                require(g > 0, "spanning vectors must be independent")
                v = [(x//g, y//g) for x, y in u]
            self.orthogonal.append(v)

    def reflection(self):
        norms = [sum(map(norm2, v)) for v in self.orthogonal]
        den = lcm(*norms)
        M = [[(den*int(i == j), 0) for j in range(4)] for i in range(4)]
        for w, size in zip(self.orthogonal, norms):
            factor = 2*(den//size)
            for i, j in product(range(4), repeat=2):
                a, b = M[i][j]
                x, y = times(w[i], star(w[j]))
                M[i][j] = (a-factor*x, b-factor*y)
        g = gcd(den, *(a for row in M for z in row for a in z))
        den //= g
        U = [[(x//g, y//g) for x, y in row] for row in M]
        # Check the claimed negative eigenspace on its original basis.
        def apply(i, v):
            terms = [times(a, b) for a, b in zip(U[i], v)]
            return sum(x for x, _ in terms), sum(y for _, y in terms)

        for i in range(4):
            for j in range(4):
                require(U[i][j] == star(U[j][i]), "adjoint")
                col = [row[j] for row in U]
                require(apply(i, col) == (den**2*(i == j), 0), "involution")
            for v in self.original:
                require(apply(i, v) == times((-den, 0), v[i]), "negative vector")
        require(sum(U[i][i][0] for i in range(4)) == (4-2*len(self.original))*den, "trace")
        return U, den


def reflected(n):
    """Column k of the inverse map on the slot at bit 1 is U[:,k]/N."""
    if isinstance(n, Subspace):
        return n.reflection()
    N = sum(map(norm2, n))
    require(N > 0, "zero normal")
    U = [[times(x, star(y)) for y in n] for x in n]
    for i, row in enumerate(U):
        for j, (r, s) in enumerate(row):
            U[i][j] = (N*(i == j) - 2*r, -2*s)
    return U, N


def endpoint(g, k, bob):
    x, y = k//2, k % 2
    r, s = g ^ x, g ^ y
    return (s, r, g ^ x ^ y) if bob else (r, s, g ^ x ^ y)


def channels(n):
    """Forward channels in the exact format of checks/strategy."""
    U, N = reflected(n)
    h = [0, 2, 1, 3]
    out = {}
    for player, bob in (("alice", 0), ("bob", 1)):
        route = []
        for g, k in product(range(2), range(4)):
            r, s, z = endpoint(g, k, bob)
            route.append(4*z+2*r+s)
        gates = {"11" if bob else "00": {"route": route}}
        for m, name in enumerate(("01", "10")):
            mats = []
            for k in range(4):
                rows = [[0]*8 for _ in range(4)]
                rows[0][k] = N
                for j in range(4):
                    r, s = U[h[k]][h[j]] if m else U[k][j]
                    rows[1 if m ^ bob else 2][4+j] = [r, s] if s else r
                mats.append(rows)
            gates[name] = dict(scale=N*N, kraus=mats)
        out[player] = gates
    return out


def columns(n):
    """The 64 Bell insertions multiplied by 2N^2, in 00 01 10 11 order."""
    U, N = reflected(n)
    basis = range(4)
    h = [0, 2, 1, 3]
    cols = [[] for _ in range(4)]
    for bob, group in ((0, 0), (1, 3)):
        for z, other in product(range(2), range(8)):
            v = {}
            for r, s in product(range(2), repeat=2):
                g = r ^ s ^ z
                a, b = (s, r) if bob else (r, s)
                j = 4*g + 2*(a ^ g) + (b ^ g)
                v[2*r+s, other if bob else j, j if bob else other] = (N*N, 0)
            cols[group].append(v)

    def inv(m, g, k):
        if not g:
            return [(k, (N, 0))]
        return [(4+i, U[h[i]][h[k]] if m else U[i][k]) for i in basis]

    for m, a, b in product(range(2), basis, basis):
        v = {}
        for r, s in product(range(2), repeat=2):
            for i, x in inv(m, s if m else r, a):
                for j, y in inv(m, r if m else s, b):
                    z = times(x, y)
                    if z != (0, 0):
                        v[2*r+s, i, j] = z
        cols[m+1].append(v)
    return [c for group in cols for c in group], 4*N**4


def inner(x, y):
    a = b = 0
    for k, v in x.items():
        if k in y:
            r, s = times(star(v), y[k])
            a += r
            b += s
    return a, b


def problem(n, weights):
    cols, den = columns(n)
    keep = [i for i in range(64) if weights[i//16]]
    gram = [[inner(cols[i], cols[j]) for j in keep] for i in keep]
    for i, u in enumerate(keep):
        for j, v in enumerate(keep):
            if u//16 == v//16:
                require(gram[i][j] == (den*(i == j), 0), "isometry failed")
    real = [[x for x, _ in row] for row in gram]
    imag = [[y for _, y in row] for row in gram]
    if any(any(row) for row in imag):
        real = ([a+[-v for v in b] for a, b in zip(real, imag)] +
                [b+a for a, b in zip(real, imag)])
        keep *= 2
    require(all(list(col) == row for col, row in zip(zip(*real), real)), "symmetry")
    rates = [weights[i//16] for i in keep]
    # Positive row scaling gives the same pivot signs as the symmetric test.
    mat = [[r*x for x in row] for r, row in zip(rates, real)]
    return cols, keep, mat, den*sum(weights)


def negative(matrix, den, a, b, vector=False):
    """Test a*den I - b*matrix. Zero pivots need their whole row tested."""
    n = len(matrix)
    rows = [[-b*x for x in row] for row in matrix]
    for i, row in enumerate(rows):
        row[i] += a*den
    for i, row in enumerate(rows):
        d = row[i]
        if d <= 0:
            j = next((k for k in range(i+1, n) if row[k]), None)
            if d == 0 and j is None:
                continue
            if not vector:
                return True
            v = [Q(0)]*n
            if d < 0:
                v[i] = Q(1)
            else:
                # Row scales can differ. Evaluate the cross term in row j.
                v[j] = Q(1)
                v[i] = -Q(abs(rows[j][j])+1, 2*rows[j][i])
            for k in range(i-1, -1, -1):
                if rows[k][k]:
                    v[k] = -sum((x*y for x, y in zip(rows[k][k+1:], v[k+1:]) if x),
                                Q(0))/rows[k][k]
            return integers(v)
        for k in range(i+1, n):
            dst = rows[k]
            c = dst[i]
            if c:
                z = gcd(c, d)
                u, t = d//z, c//z
                tail = [x*u-y*t for x, y in zip(dst[i+1:], row[i+1:])]
                z = gcd(*tail)
                dst[i+1:] = [x//z for x in tail] if z > 1 else tail
    return None if vector else False


def witness(cols, keep, v):
    acc = defaultdict(lambda: [0, 0])
    width = len(set(keep))
    for i, (index, a) in enumerate(zip(keep, v)):
        if not a:
            continue
        for k, (x, y) in cols[index].items():
            r, s = (-y, x) if i >= width else (x, y)
            acc[k][0] += a*r
            acc[k][1] += a*s
    factor = gcd(*(t for row in acc.values() for t in row))
    require(factor > 0, "zero witness")
    return [[*k, x//factor, y//factor] for k, (x, y) in sorted(acc.items()) if x or y]


def play(n, state):
    """Score by forward action of the decoders, without the insertion matrix."""
    U, N = reflected(n)
    results = [defaultdict(lambda: [0, 0]) for _ in range(4)]

    def add(q, k, v):
        acc = results[q][k]
        acc[0] += v[0]
        acc[1] += v[1]

    seen = set()
    mass = 0
    for line in state:
        require(type(line) is list and len(line) == 5 and all(type(x) is int for x in line),
                "expected integer coordinates")
        key, i, j, x, y = line
        require(0 <= key < 4 and 0 <= i < 8 and 0 <= j < 8 and
                (key, i, j) not in seen, "invalid state address")
        seen.add((key, i, j))
        r, s = divmod(key, 2)
        a, k = divmod(i, 4)
        b, l = divmod(j, 4)
        mass += x*x+y*y
        for who, g, u, other in ((0, a, k, j), (1, b, l, i)):
            r0, s0, z = endpoint(g, u, who)
            if (r0, s0) == (r, s):
                add(3*who, (z, other), (x, y))
        for m in range(2):
            if (a, b) != ((s, r) if m else (r, s)):
                continue
            h = [0, 2, 1, 3] if m else [0, 1, 2, 3]
            for u, v in product(range(4), repeat=2):
                p = U[h[u]][h[k]] if a else (N*(k == u), 0)
                q = U[h[v]][h[l]] if b else (N*(l == v), 0)
                add(m+1, (u, v), times((x, y), times(p, q)))
    require(mass > 0, "empty state")
    return [Q(sum(norm2(x) for x in arr.values()),
              4*mass*(1 if i in (0, 3) else N**4)) for i, arr in enumerate(results)]


def score(n, state, weights):
    probs = play(n, state)
    require(0 <= min(probs) and max(probs) <= 1, "probabilities out of range")
    return sum(a*b for a, b in zip(probs, weights))/sum(weights)


def propose(cols, keep, matrix, den, weights, digits):
    """Find a short candidate, returning None on an inconclusive approximation."""
    from pathlib import Path
    from runpy import run_path
    propose_vector = run_path(str(Path(__file__).with_name("estimate.py")))["estimate"]
    rates = [weights[j//16] for j in keep]
    try:
        return witness(cols, keep, propose_vector(matrix, den, rates, digits))
    except (ValueError, ArithmeticError):
        return None


def compress(n, weights, state, low, scale):
    # A negative direction can have huge integer coordinates. Round only
    # the witness and keep it only after a new exact physical contraction.
    peak = max(abs(t) for line in state for t in line[3:])
    step = scale*10000
    while step < peak:
        small = []
        for key, i, j, u, v in state:
            x, y = ((t*step + peak//2)//peak for t in (u, v))
            if x or y:
                small.append([key, i, j, x, y])
        if Q(low, scale) < score(n, small, weights):
            return small
        step *= step
    return state


def surpass(n, weights, low, scale):
    """Give a physical state beating the stated threshold at these gates."""
    cols, keep, matrix, den = problem(n, weights)
    state = propose(cols, keep, matrix, den, weights, len(str(scale)))
    if state and score(n, state, weights) > Q(low, scale):
        return compress(n, weights, state, low, scale)
    v = negative(matrix, den, low, scale, vector=True)
    require(v is not None, "threshold not surpassed")
    state = witness(cols, keep, v)
    require(score(n, state, weights) > Q(low, scale), "invalid negative direction")
    return compress(n, weights, state, low, scale)


def solve(n, weights, digits):
    require(type(digits) is int and 1 <= digits <= 36, "precision must be 1 to 36")
    cols, keep, matrix, den = problem(n, weights)
    scale = 10**digits
    state = propose(cols, keep, matrix, den, weights, digits)
    if state:
        value = score(n, state, weights)
        low = (scale*value.numerator-1)//value.denominator
        if 0 <= low < scale and bound_from_blocks(n, weights, low+1, scale):
            return low, low+1, compress(n, weights, state, low, scale)
    # Exact fallback. A numerical guess is never needed for correctness.
    low, high = 0, scale
    while high-low > 1:
        m = (low+high)//2
        if negative(matrix, den, m, scale):
            low = m
        else:
            high = m
    v = negative(matrix, den, low, scale, vector=True)
    require(v is not None, "missing negative direction")
    state = witness(cols, keep, v)
    value = score(n, state, weights)
    require(Q(low, scale) < value <= Q(high, scale), "state did not give the lower endpoint")
    return low, high, compress(n, weights, state, low, scale)


def bound_from_blocks(n, weights, high, scale):
    """Independent upper test by eliminating a Hermitian matrix in 2x2 real blocks.

    The unscaled input is computed from the reverse inner products. Keep
    each Gaussian row as a pair. This avoids realification in the verifier.
    """
    cols, den = columns(n)
    indices = [i for i in range(64) if weights[i//16]]
    mat = []
    for i in indices:
        b = scale * weights[i//16]
        v = []
        for j in indices:
            x, y = inner(cols[j], cols[i])
            v.append((high*den*sum(weights)*(i == j)-x*b, y*b))
        mat.append(v)
    for k, row in enumerate(mat):
        p, q = row[k]
        if q or p < 0:
            return False
        if not p:
            if any(a or b for a, b in row[k+1:]):
                return False
            continue
        for t in mat[k+1:]:
            a, b = t[k]
            if not a and not b:
                continue
            tail = [(p*r-a*x+b*y, p*s-b*x-a*y) for (r, s), (x, y) in
                    zip(t[k+1:], row[k+1:])]
            g = gcd(*(v for pair in tail for v in pair)) or 1
            t[k+1:] = [(r//g, s//g) for r, s in tail]
    return True
