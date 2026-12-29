"""Linear forms for the address angle certificate. Standard library only.

Rational coefficients are enough for every block and equality. Each symbol
is a hashable tuple. Off-diagonal entries are ordinary matrix entries.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement as upper, permutations, product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
GROUP = (0, 1, 2, 3)
PERM = tuple((0,) + v for v in permutations(GROUP[1:]))


class Form(dict):
    """A rational linear form indexed by moment names."""

    def __add__(self, other):
        out = Form(self)
        if other != 0:
            for key, number in other.items():
                out[key] = out.get(key, 0) + number
        return out

    __radd__ = __add__

    def __mul__(self, number):
        return Form({key: number * value for key, value in self.items()})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other * (-1)


def moment(*name):
    return Form({name: 1})


def allowed(part):
    return BITS if part else (0,)


def offsets(part):
    return GROUP if part else (0,)


def flag(i):
    return int(i != 0)


def chi(i, j):
    return -1 if i and j and i != j else 1


def mu(x, f, a, b):
    if a > x or b > f:
        return Form()
    return moment("mu", *sorted(((x, a), (f, b))))


def mass(a, b):
    return sum(mu(x, f, a, b) for x, f in PAIRS)


def G(layer, l, r, s, m, p, q):
    """Entries of D and B, averaged over the three symmetries."""
    if (r and not l[0]) or (s and not l[1]) or (p and not m[0]) or (q and not m[1]):
        return Form()
    images = ((l, r, s, m, p, q), (m, p, q, l, r, s),
              (l[::-1], s, r, m[::-1], q, p), (m[::-1], q, p, l[::-1], s, r))
    key = min((i, j, h[a], h[b], h[c], h[d])
              for i, a, b, j, c, d in images for h in PERM)
    return moment(layer, *key)


def combinations():
    """Five sums, five zero-mean contrasts and one alternating sum."""
    for mode in range(3):
        result = []
        for a, b in ((0, 0), (1, 0), (0, 1), (1, 1), (1, 2)):
            orbit = sorted({(g[a], g[b]) for g in PERM})
            if mode == 0:
                result.append([(r, s, 1) for r, s in orbit])
            if mode == 1 and len(orbit) > 1:
                if len(orbit) == 6:
                    result.append([(r, s, 2 if s == 1 else -1) for r, s in orbit])
                result.append([(r, s, 2 if (r or s) == 1 else -1) for r, s in orbit])
            if mode == 2 and len(orbit) == 6:
                result.append([(r, s, 1 if s == r % 3 + 1 else -1) for r, s in orbit])
        yield result


def table(blocks, equations):
    for sign in (-1, 1):
        for basis in combinations():
            rows = [(l, v) for l in PAIRS for v in basis
                    if v[0][0] in offsets(l[0]) and v[0][1] in offsets(l[1])]

            def entry(l, u, m, v):
                return sum(a * b * (G("D", l, r, s, m, p, q) +
                                    sign * G("B", l, r, s, m, p, q))
                           for r, s, a in u for p, q, b in v)
            blocks.append([[entry(*u, *v) for v in rows] for u in rows])

    for l, m in upper(PAIRS, 2):
        x, f = l
        if l == m and x:
            for i in allowed(f):
                blocks.append([[F(1, 4) * mu(x, f, 1, i) - F(3, 4) * mu(x, f, 0, i)]])
        for a, b in PAIRS:
            value = sum((G("D", l, r, s, m, r, s) for r, s in product(GROUP, repeat=2)
                         if (flag(r), flag(s)) == (a, b)), Form())
            if value:
                equations.append(value - (mu(x, f, a, b) if l == m else Form()))
        for j, k in ((0, 1), (1, 1), (1, 2)):
            value = sum(G("D", l, r, j, m, r ^ k, j) for r in GROUP)
            if value:
                equations.append(value)

    for name, layer, i, j in (("v", "D", 0, 0), ("w", "D", 0, 1), ("u", "D", 1, 1),
                               ("VV", "B", 0, 0), ("TT", "B", 1, 1)):
        choices = ([(0, r) for r in GROUP[1:]], [(r, 0) for r in GROUP[1:]])
        value = sum(G(layer, l, r, s, m, p, q) for r, s in choices[i]
                    for p, q in choices[j] for l, m in product(PAIRS, repeat=2))
        equations.append(moment(name) - value)


ROWS = ((0, 0), (1, 0), (1, 1))


def W(x, y, i, j):
    def exchange(k):
        return (1 - k[0], *k[1:])
    if x > y:
        return W(y, x, exchange(i), exchange(j))
    pair = sorted((i, j))
    if x == y:
        pair = min(pair, sorted((exchange(i), exchange(j))))
    return moment("W", x, y, *pair)


def cells(blocks, equations):
    for x in BITS:
        for y in range(x + 1):
            rows = [(0, *a, r) for a in ROWS for r in allowed(y)]
            rows += [(1, *a, r) for a in ROWS for r in allowed(x)]
            blocks.append([[W(x, y, a, b) for b in rows] for a in rows])

        def left(y, a, b, k):
            return W(x, y, (0, *a, k), (0, *b, k))
        for a, b in upper(ROWS, 2):
            rhs = sum(mu(x, a[0], r, a[1]) for r in BITS) if a == b else Form()
            equations.append(sum(left(y, a, b, 0) for y in BITS) - rhs)
        blocks.append([[F(1, 4) * left(1, a, b, 0) - left(1, a, b, 1)
                        for b in ROWS] for a in ROWS])


def K(a, b, i, j):
    return moment("K", *sorted(((a, i), (b, j))))


def selection(x, a):
    if not x:
        return ((0, 1),)
    return ((1, 1),) if not a else ((0, 1), (1, -1))


def overlaps(equations):
    for (a, i), (b, j) in product(PAIRS, repeat=2):
        value = Form()
        for l in PAIRS:
            x, f = l
            if a > x or i > f:
                continue
            for m in PAIRS:
                y, e = m
                if b > y or j > e:
                    continue
                part = F(1, 2) * sum(
                    chi(r, p) * chi(s, q) * G("B", l, r, s, m, p, q)
                    for r, s, p, q in product(GROUP, repeat=4)
                    if (flag(r), flag(s), flag(p), flag(q)) == (a, i, b, j))
                if (l, a, i) <= (m, b, j):
                    cell = sum(c * d * W(x, y, (0, f, i, t), (1, e, j, r))
                               for r, c in selection(x, a) for t, d in selection(y, b))
                    equations.append(cell - part)
                value += part
        if (a, i) <= (b, j):
            equations.append(K(a, b, i, j) - value)


def private_entry(v, k, t, keep):
    def expand(row):
        side, l, r, a = row
        if side:
            return [(1, 1, l, r, v)]
        return [(chi(s, v), 0, l, r, s) for s in offsets(l[1]) if flag(s) == a]
    full = sum(a * b * G("D" if i == j else "B", l, r, s, m, p, q)
               for a, i, l, r, s in expand(k) for b, j, m, p, q in expand(t))
    if k[0] or t[0]:
        return full
    _, l, r, i = k
    _, m, s, j = t
    key = min((h[v], *sorted(((l, h[r], i), (m, h[s], j)))) for h in PERM)
    projected = moment("C", *key)
    return projected if keep else full - projected


def private_blocks(blocks, equations):
    for v, keep in PAIRS:
        rows = [(0, l, r, i) for l in PAIRS for r in offsets(l[0]) for i in allowed(l[1])]
        rows += [(1, l, r, 0) for l in PAIRS if l[0] == 1 - keep and v in offsets(l[1])
                 for r in offsets(l[0])]
        blocks.append([[private_entry(v, a, b, keep) for b in rows] for a in rows])
    for x in BITS:
        for (f, i), (e, j) in upper(ROWS, 2):
            entry = W(x, 0, (0, f, i, 0), (0, e, j, 0))
            total = sum(private_entry(v, (0, (x, f), r, i), (0, (x, e), r, j), 1)
                        for v in GROUP for r in offsets(x))
            equations.append(F(1, 4) * total - entry)


def comparison():
    blocks, equations = [], []
    table(blocks, equations)
    cells(blocks, equations)
    overlaps(equations)
    private_blocks(blocks, equations)
    n, p, h, _ = (mass(*pair) for pair in PAIRS)
    N = 2 * sum(mass(*pair) for pair in PAIRS)
    overlap = sum(K(a, b, i, j) for a, b in PAIRS for i, j in PAIRS)
    means = 2 * n + p + h + 4 * sum(K(0, b, a, 0) for a, b in PAIRS)
    v, u, w, vv, tt = (moment(k) for k in ("v", "u", "w", "VV", "TT"))
    diff = 2 * (v + u - 2 * w - vv - tt + 4 * K(0, 1, 1, 0))
    loss = 2 * (p + h + n - 2 * K(0, 0, 0, 0))
    return blocks, equations, (N, overlap, means, diff, loss)
