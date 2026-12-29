"""Integer building blocks for the three-copy calculation."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multi, permutations, product
from math import factorial, prod

SLOTS = (0, 1, 2)
SWAPS = (SLOTS, (1, 0, 2), (2, 1, 0), (1, 2, 0), (2, 0, 1))
TESTS = (((0, 1),), ((1, 1),), ((0, 8), (1, -3), (2, -3), (3, 1), (4, 1)))
ONE = [tuple(int(a == b) for a in SLOTS) for b in SLOTS]
TWO = [tuple(1 - z for z in p) for p in ONE]
LEVELS = [[(0, 0, 0)], ONE, TWO, [(1, 1, 1)]]
LETTERS = [pair for r in LEVELS for pair in product(r, repeat=2)]
DIAGONAL = [j for j, (a, b) in enumerate(LETTERS) if a == b]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sign(p):
    return (-1)**sum(a > b for a, b in combinations(p, 2))


def multiplicity(w):
    return factorial(len(w)) // prod(factorial(i) for i in Counter(w).values())


def permute(p, g):
    return tuple(p[i] for i in g)


def lookup(f):
    first = bytes(LETTERS.index(f(x, y)) for x, y in LETTERS)
    need(len(set(first)) == 20, "letter permutation")
    return first + bytes(range(20, 256))


def change(w, table):
    return bytes(sorted(w.translate(table)))


def column(g):
    return lookup(lambda x, y: (x, permute(y, g)))


COL = [column(g) for g in SWAPS]
TAU = lookup(lambda x, y: ((1 - y[0],) + x[1:], (1 - x[0],) + y[1:]))
TRANS = lookup(lambda x, y: (y, x))


def symmetries(m):
    for g, rev, flip in product(permutations(SLOTS), (False, True), range(m % 2 + 1)):
        def one(p):
            return tuple(p[i] ^ flip for i in g)
        u = lookup(lambda x, y: (one(y), one(x)) if rev else (one(x), one(y)))
        v = bytes([0] + [1 + g.index(i) for i in SLOTS] + [4]) + bytes(range(5, 256))
        yield u, v, sign(g) * (-1 if rev else 1)


def basis_row(x, y):
    """I, I - 2F_12, I - 2F_02, I - 2F_01, 2(F_012 - F_021)."""
    same = int(x == y)
    match = [int(x == permute(y, g)) for g in ((0, 2, 1), SWAPS[2], SWAPS[1])]
    last = 2 * (int(x == permute(y, SWAPS[3])) - int(x == permute(y, SWAPS[4])))
    return (same, *(same - 2 * w for w in match), last)


B = tuple(basis_row(x, y) for x, y in LETTERS)
WEIGHT = (8, 24, 24, 24, 48)
for i, j in product(range(5), repeat=2):
    need(sum(b[i] * b[j] for b in B) == (WEIGHT[i] if i == j else 0), "local Gram")


@cache
def dual(j):
    """The j-th coefficient of 2 B_i F_01, as a linear form in the input."""
    d = {}
    for i in range(5):
        a = 2 * sum(B[x][j] * B[COL[1][x]][i] for x in range(20))
        v, r = divmod(a, WEIGHT[j])
        need(not r, "integral column action")
        if v:
            d[bytes([i])] = v
    return d


def multiply(P, Q):
    """Multiply polynomials whose monomials are sorted byte strings."""
    out = Counter()
    for x, a in P.items():
        for y, b in Q.items():
            out[bytes(sorted(x + y))] += a * b
    return {w: a for w, a in out.items() if a}


@cache
def trace_action(v):
    out = {b"": 1}
    for i in v:
        out = multiply(out, dual(i))
    return tuple(out.items())


@cache
def monomials(shape):
    a, b, c = shape
    return list(product(multi(SLOTS, a-b), multi(SLOTS, b-c)))


def counts(shape, pair):
    x, y = pair
    return tuple(x.count(i) + shape[1] - y.count(i) for i in SLOTS)


def labels(m, allowed, kind, name):
    """Lexicographic list of the allowed measured monomials for one block."""
    need(len(name) == 8 and name.isdigit(), "diagram syntax")
    a, x1, x2, x3, y1, y2, y3, d = map(int, name)
    x, y = (x1, x2, x3), (y1, y2, y3)
    need(a + sum(x) + sum(y) + d == m and x1 >= x2 >= x3 and y1 >= y2 >= y3,
         "diagram size or shape")
    pairs = []
    for p, q in product(monomials(x), monomials(y)):
        ns = [d + sum(y) + i - j for i, j in zip(counts(x, p), counts(y, q))]
        if kind:
            ns[0] = m - ns[0]
        if all(v in allowed for v in ns):
            pairs.append((p, q))
    return (a, x, y, d), pairs


@cache
def minor(row, col):
    return {bytes(sorted(3*i + j for i, j in zip(row, p))): sign(col) * sign(p)
            for p in permutations(col)}


@cache
def symmetrize(row, col, wedge):
    """Fix the ordering on the left. Sum over every ordering on the right."""
    if not row:
        return {b"": 1}

    def choose(i):
        return ((i+1) % 3, (i+2) % 3) if wedge else (i,)

    total = Counter()
    for j, coefficient in Counter(col).items():
        k = col.index(j)
        rest = symmetrize(row[1:], col[:k] + col[k+1:], wedge)
        P = multiply(minor(choose(row[0]), choose(j)), rest)
        for t, v in P.items():
            total[t] += coefficient * v
    return {t: v for t, v in total.items() if v}


@cache
def trit(offset, shape, p, q):
    u = symmetrize(p[0], q[0], False)
    v = symmetrize(p[1], q[1], True)
    G = multiply(u, v)
    for _ in range(shape[2]):
        G = multiply(G, minor(SLOTS, SLOTS))
    return [(bytes(z + offset for z in w), c) for w, c in G.items()]


def measured(shape, p, q):
    a, x, y, d = shape
    start, end = bytes(a), bytes([19])*d
    return [(start + r + s + end, u*v)
            for r, u in trit(1, x, p[0], q[0]) for s, v in trit(10, y, p[1], q[1])]


@cache
def entry(index, g, spin):
    """On an unused site the transpose is followed by Y. Its phases supply a sign."""
    r, c = LETTERS[index]
    s = -1 if spin and r[0] != c[0] else 1
    loc = COL[g][TAU[index] if spin else index]
    return {bytes([j]): s*v for j, v in enumerate(B[loc]) if v}


@cache
def bilinear(i, j, g, spin):
    D = ((1, -1, 0), (1, 1, -2))
    y = Counter()
    for a, b in product(SLOTS, repeat=2):
        for t, v in entry(1+3*a+b, g, spin).items():
            y[t] += D[i][a] * D[j][b] * v
    return dict(y)


@cache
def ordered(n, i, j, g, spin):
    x, y = (0,)*(n-i) + (1,)*i, (0,)*(n-j) + (1,)*j
    S = Counter()
    for v in permutations(y):
        C = {b"": 1}
        for a, b in zip(x, v):
            C = multiply(C, bilinear(a, b, g, spin))
        S.update(C)
    return S


@cache
def unmeasured(u, h, t, g, spin):
    n = h - 2*t
    base = {b"": 1}
    for _ in range(u-h):
        base = multiply(base, entry(0, g, spin))
    if t:
        det = Counter(multiply(bilinear(0, 0, g, spin), bilinear(1, 1, g, spin)))
        det.subtract(multiply(bilinear(0, 1, g, spin), bilinear(1, 0, g, spin)))
        for _ in range(t):
            base = multiply(base, det)
    return [[multiply(base, ordered(n, i, j, g, spin)) for j in range(n+1)]
            for i in range(n+1)]
