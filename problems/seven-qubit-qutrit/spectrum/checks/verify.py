"""Exact checks for the pair spectrum. Standard library only.

Use the exchange matrices on three copies and alternating determinants.
The separate audit works with the bit actions of individual Paulis.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb, gcd
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"
COLUMNS = tuple(product(range(2), repeat=3))


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def matrix(f):
    return tuple(tuple(f(i, j) for j in range(8)) for i in range(8))


def product8(a, b):
    return matrix(lambda i, k: sum(a[i][j]*b[j][k] for j in range(8)))


def lin(*terms):
    return matrix(lambda i, j: sum(n*q[i][j] for n, q in terms))


def inner(a, b):
    return sum(x*y for u, v in zip(a, b) for x, y in zip(u, v))


def swap(i, j):
    def action(x):
        t = list(COLUMNS[x])
        t[i], t[j] = t[j], t[i]
        return COLUMNS.index(tuple(t))
    return matrix(lambda x, y: int(y == action(x)))


def reverse_first(t):
    # Trace and replace on qubit zero, then subtract the original matrix.
    return matrix(lambda i, j: int(i//4 == j//4) *
                  (t[i % 4][j % 4] + t[4+i % 4][4+j % 4]) - t[i][j])


I = swap(0, 0)
F, G, H = swap(0, 1), swap(0, 2), swap(1, 2)
P, Q, R = [lin((2, s), (-1, I)) for s in (F, G, H)]
LETTERS = (I, P, Q, R, lin((1, R), (-1, product8(P, Q))))
OPS = I, F, G, product8(F, G), product8(G, F)
PROBES = ({1: 1, 2: -1}, {1: 1, 2: 1, 4: -2}, {0: 1})


def swap_table():
    # Twice right multiplication by F in the integer letter basis.
    for i, a in enumerate(LETTERS):
        for j, b in enumerate(LETTERS):
            check(inner(a, b) == 8*(1, 3, 3, 3, 6)[i]*int(i == j),
                  "local orthogonality")
    cols = []
    for a in LETTERS:
        x = lin((2, product8(a, F)))
        col = [inner(x, b)//inner(b, b) for b in LETTERS]
        check(lin(*zip(col, LETTERS)) == x, "exchange coefficients")
        cols.append(col)
    return [{(i,): col[j] for i, col in enumerate(cols) if col[j]}
            for j in range(5)]


EXCHANGE = swap_table()


def append(row, other, scale=1):
    for index, value in other.items():
        if index is not None:
            n = row.get(index, 0)+scale*value
            if n:
                row[index] = n
            elif index in row:
                del row[index]


def multiply(a, b):
    result = Counter()
    for s, p in a.items():
        for t, q in b.items():
            result[tuple(sorted(s+t))] += p*q
    return {u: v for u, v in result.items() if v}


@cache
def exchange(w):
    if not w:
        return {(): 1}
    return multiply(exchange(w[:-1]), EXCHANGE[w[-1]])


@cache
def entries(op, flip):
    mats = [product8(a, OPS[op]) for a in LETTERS]
    if flip:
        mats = [reverse_first(t) for t in mats]

    def position(i, j):
        out = {}
        for k, t in enumerate(mats):
            b = sum(x*y*t[r][s] for r, x in PROBES[i].items()
                    for s, y in PROBES[j].items())
            if b:
                out[k,] = b
        return out
    return [[position(i, j) for j in range(3)] for i in range(3)]


@cache
def sym(op, flip, n):
    if not n:
        return {(0, 0): {(): 1}}
    mat = entries(op, flip)
    result = {}
    for (i, j), p in sym(op, flip, n-1).items():
        for a, b in product(range(2), repeat=2):
            append(result.setdefault((i+a, j+b), {}), multiply(p, mat[a][b]))
    return result


@cache
def probes(op, flip, n, r, k):
    t = entries(op, flip)
    determinant = multiply(t[0][0], t[1][1])
    append(determinant, multiply(t[1][0], t[0][1]), -1)
    fixed = {(): 1}
    for a in [determinant]*k+[t[2][2]]*(n-r):
        fixed = multiply(fixed, a)
    return {ij: multiply(fixed, p) for ij, p in sym(op, flip, r-2*k).items()}


@cache
def weights(word):
    return tuple(len(word)-word.count(0)-word.count(i) for i in (3, 2, 1))


@cache
def key(slots, a, b):
    triple = (a.count(4), b.count(4))
    if sum(triple) % 2:
        return None
    indices = []
    for d, i, j in zip(slots, weights(a), weights(b), strict=True):
        if d and (i % 2 or j):
            return None
        indices.append((d if i or j else 0, i, j))
    return triple, tuple(sorted(indices))


ONE = key((0, 0, 0), (0,)*7, ())


def square(i, j, a, b, n):
    check(0 <= i <= n and 0 <= j <= 7-n, "weight")
    w = (0,)*(n-i)+(1,)*i
    v = (0,)*(7-n-j)+(1,)*j
    label = key((a, b, 0), w, v)
    return {} if label is None else {label: 3**(i+j)*comb(n, i)*comb(7-n, j)}


def relation(c, x, y, rank):
    i, j = weights(x)[0], weights(y)[0]
    d, e, _ = c
    if d != e:
        check(rank == 32 and i+j == 0, "mixed relation without orthogonality")
        scale = 1
    else:
        if d:
            check((rank == 4 and i+j == 0) or
                  (rank in (2, 32) and not i % 2 and j == 0), "spin compression")
            scale = rank
        else:
            check(i+j <= 2, "code compression")
            scale = 3
    out = {}
    for u, a in exchange(x).items():
        for v, b in exchange(y).items():
            k = key(c, u, v)
            if k is not None:
                out[k] = out.get(k, 0)+scale*a*b
    if d == e:
        append(out, {key(c, x, y): 1}, -128)
    return {k: v for k, v in out.items() if v}


def matrix_form(tag, label, r, k, s, l, v, rank):
    n = 3 if rank == 32 else 7
    if tag == "A":
        check(label == "-" and s == l == 0 and len(v) == 2, "weight square")
        row = {}
        for a, b in product(range(2), repeat=2):
            append(row, square(r, k, a, b, n), v[a]*v[b])
        return row
    check(0 <= 2*k <= r <= n and 0 <= 2*l <= s <= 7-n, "probe shape")
    width = s-2*l+1
    size = width*(r-2*k+1)
    check(len(v) == (2 if tag == "c" else 1)*size, "probe length")
    check(rank != 32 or tag in ("m", "c", "t"), "split operator")
    c = tuple(map(int, label))
    if tag == "c":
        check(label in ("0", "1"), "stacked probe")
    else:
        check(c in COLUMNS, "state labels")
        if tag == "b":
            check(c[:2] == (0, 0), "rank three repetition")
        if tag == "d":
            check(c[:2] == (1, 1), "spin repetition")
        if tag == "t":
            check(c == (0, 0, 0), "code triple")
        if tag == "u":
            check(c == (1, 1, 1), "spin triple")
    ops = {"m": (1,), "q": (1,), "c": (0, 1), "b": (3, -1),
           "d": (rank, -1), "t": (8, -3, -3, 1, 1),
           "u": (rank**2-1, -rank, -rank, 1, 1)}
    check(tag in ops, "probe type")
    out = Counter()
    full = range(2) if tag == "c" else range(1)
    for op, f in enumerate(ops[tag]):
        if not f:
            continue
        left = probes(op, tag != "m", n, r, k)
        right = probes(op, tag != "m", 7-n, s, l)
        for p, q in product(full, repeat=2):
            slots = (q, p, c[0]) if tag == "c" else c
            for (a, b), poly in right.items():
                inside = {}
                for (i, j), g in left.items():
                    x, y = v[p*size+i*width+a], v[q*size+j*width+b]
                    if x*y:
                        append(inside, g, f*x*y)
                for u, z in inside.items():
                    for w, a0 in poly.items():
                        idx = key(slots, u, w)
                        if idx is not None:
                            out[idx] += z*a0
    return {k: m for k, m in out.items() if m}


def parse_test(fields, rank):
    if rank != 32:
        fields = fields[:4]+["0", "0"]+fields[4:]
    r, k, s, l, m, *v = map(int, fields[2:])
    check(m > 0 and any(v), "nonpositive multiplier or empty vector")
    return m, matrix_form(fields[0], fields[1], r, k, s, l, v, rank)


def reduce_row(row, pivots):
    row = dict(row)
    while row:
        k = max(row)
        if k not in pivots:
            break
        p = pivots[k]
        x, y = p[k], -row[k]
        d = gcd(x, y)
        row = {j: n*(x//d) for j, n in row.items()}
        append(row, p, y//d)
        d = gcd(*row.values())
        if d > 1:
            row = {j: n//d for j, n in row.items()}
    return row


@cache
def reduced(rank):
    pivots = {}
    for a in (0, 1):
        for w in combinations_with_replacement(range(5), 7):
            i = weights(w)[0]
            if a == 0 and i > 2 or a == 1 and (i % 2 or rank == 4 and i):
                continue
            for b in (0, 1):
                row = reduce_row(relation((a, a, b), w, (), rank), pivots)
                if row:
                    check(max(row) != ONE, "inconsistent normalization")
                    pivots[max(row)] = row
    check(len(pivots) == {2: 77, 4: 63}[rank], "equation rank")
    return pivots


def digest(state, row):
    state.update((repr(sorted(row.items()))+"\n").encode("ascii"))


def spectrum(rank, lines):
    title, d, t, p = lines[0].split()
    t, p = int(t), int(p)
    check(title == "P" and int(d) == rank and t > 0 and p > 0, "header")
    check(1000*p > (271 if rank == 2 else 62)*t, "insufficient margin")
    delta = {ONE: (192 if rank == 2 else 47)*t-p}
    append(delta, square(2, 0, 0, 1, 7), (100 if rank == 2 else 16)*t)
    if rank == 2:
        append(delta, square(2, 0, 1, 1, 7), 7*t)
    h = sha256()
    for line in lines[1:]:
        m, row = parse_test(line.split(), rank)
        digest(h, row)
        append(delta, row, -m)
    eq = reduced(rank)
    check(not reduce_row(delta, eq), "nonzero spectral residual")
    print("rank", rank, "directions", len(lines)-1, "pivots", len(eq),
          "sha256", h.hexdigest(), flush=True)


def special(tag):
    det = key((1, 1, 1), (0, 4, 4), (0,)*4)
    tri = key((1, 1, 1), (1, 2, 3), (0,)*4)
    if tag == "determinant":
        return {det: 108}
    if tag == "W":
        return {det: 108, tri: 162, ONE: -6}
    check(tag == "N", "spin identities")
    row = {ONE: -3}
    append(row, square(2, 0, 1, 1, 3), 1)
    return row


def triple(lines):
    tag, q = lines[0].split()
    q = int(q)
    check(q > 0 and tag == "M", "triple scale")
    v = {}
    for i, j in [(1, 1), (0, 2)]:
        append(v, square(i, j, 0, 0, 3), 243*q)
    append(v, special("determinant"), -4*q)
    h = sha256()
    tests = eqs = 0
    for line in lines[1:]:
        f = line.split()
        if f[0] == "E":
            check(len(f) == 4 and len(f[2]) == 7 and set(f[2]) <= set("01234"),
                  "relation label")
            c = tuple(map(int, f[1]))
            check(c in COLUMNS, "relation slots")
            w = tuple(map(int, f[2]))
            row = relation(c, w[:3], w[3:], 32)
            m = int(f[3])
            eqs += 1
        elif f[0] in ("N", "W"):
            check(len(f) == 2, "special relation")
            row, m = special(f[0]), int(f[1])
            eqs += 1
        else:
            m, row = parse_test(f, 32)
            tests += 1
        digest(h, row)
        append(v, row, m)
    k = v.pop(ONE, 0)
    remainder = sum(abs(n) for n in v.values())
    check(100*k > 5293*q and 1000*k < 52935*q and k+remainder < 53*q and 100000*remainder < q,
          "triple bound")
    print("triple", tests, "directions", eqs, "relations", "sha256", h.hexdigest())
    print("intercept", k, "absolute remainder", remainder, "denominator", q)


def main():
    for n in (2, 4):
        spectrum(n, (DATA / ("rank%d.txt" % n)).read_text("ascii").splitlines())
    triple((DATA / "triple.txt").read_text("ascii").splitlines())


if __name__ == "__main__":
    main()
