"""Expand the fourth-order loss at the three-cycle pair by exact series.

Only the standard library and the project's exact cubic field are used.
"""
import gzip
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
base = HERE.parent
field = run_path(str(base / "readouts.py"))
S, F, require = (field[k] for k in ("S", "Field", "require"))
ZERO, ONE, t = F(), F(1), F(2)/S
B, Q, J = range(2), range(4), range(8)
PERM = [(0, 5, 3, 1, 2, 7, 4, 6), (0, 3, 5, 1, 4, 7, 2, 6)]
OCC = (0, 1, 2, 4, 5, 6)
ANGLES = {1: (0, (1, 1), 1), 2: (0, (-1, 1), 0), 3: (0, (1, -1), 1),
          4: (1, (1, 1), 1), 5: (1, (-1, 1), 0)}
# Each coefficient in a word is multiplied by i to the power of its phase.
PHASE = [0]+[ANGLES[v][2] for v in ANGLES]
EDGES = list(combinations(range(6), 2))
STATES = list(product(Q, B, B, Q, B))  # address, branch, inserted bit, free, kernel column


def add(d, k, x):
    if x == 0:
        return
    if k in d:
        x += d[k]
        if x == 0:
            del d[k]
            return
    d[k] = x


def extend(d, src, c=ONE):
    for k, x in src.items():
        add(d, k, c*x)


def kernel():
    z = {}
    for a, i, k, l, e in STATES:
        w = 2*k+e if i == 0 else 2*e+k
        v = 2*e+k if i == 0 else 2*k+e
        if l == e and a == w:
            z[a, i, k, l, e] = ONE
        if l == 2 and k == 1-e and a == v:
            z[a, i, k, l, e] = t
    return z


def phase(w):
    return sum(PHASE[j] for j in w)


def degree(w):
    return sum(1+(j >= 6) for j in w)


def null(rows, n, with_pivots=False):
    """Sparse echelon form and one null vector for each free column."""
    piv = {}
    for row in rows:
        v = row.copy()
        while v:
            j = min(v)
            if j not in piv:
                a = v.pop(j).inverse()
                piv[j] = {k: a*b for k, b in v.items()}
                break
            c = v.pop(j)
            extend(v, piv[j], -c)
    ans = []
    for k in range(n):
        if k not in piv:
            v = {k: ONE}
            for j in sorted(piv, reverse=True):
                vj = sum((v[r]*piv[j][r] for r in piv[j].keys() & v.keys()), ZERO)
                if vj != ZERO:
                    v[j] = -vj
            ans.append(v)
    return (ans, set(piv)) if with_pivots else ans


def tangent():
    """Linearized bit Gram conditions relative to K, including the last free slot."""
    z = kernel()
    states = {u: k for k, u in enumerate(STATES)}
    for im in B:
        rows = []
        for i, l, m, diag in product(B, Q, Q, B):
            if l == m == 3:
                continue
            row = {}
            terms = [(0, 1, 1)] if not diag else [(0, 0, 1), (1, 1, -1)]
            for k, h, sign in terms:
                for a, e in product(Q, B):
                    left, right = (a, i, k, l, e), (a, i, h, m, e)
                    if right in z:
                        add(row, states[left], sign*z[right])
                    if left in z:
                        add(row, states[right], (-1)**im*sign*z[left])
            rows.append(row)
        for v in null(rows, len(states)):
            yield im, {STATES[j]: x for j, x in v.items()}


def skew():
    """A real basis of the two skew-Hermitian perturbations."""
    for i in B:
        for j in J:
            yield 1, {(i, j, j): ONE}
        for j, k in combinations(J, 2):
            for p in B:
                yield p, {(i, j, k): ONE, (i, k, j): F(2*p-1)}


W, Y = {}, {}


def setup():
    W.clear()
    Y.clear()
    del PHASE[6:]
    for group, vectors in [(W, tangent()), (Y, skew())]:
        for p, v in vectors:
            group[len(PHASE)] = v
            PHASE.append(p)
    require((len(W), len(Y), len(EDGES)) == (166, 128, 15), "block sizes")


def aop(k, bit):
    _, signs, _ = ANGLES[k]
    return bit ^ (k != 3), signs[bit]


def apply_angle(words, op, reverse=False):
    """Exponential on a sparse table with noncommuting coefficients on the left."""
    result = words.copy()
    layer = words
    for n in range(1, 5):
        coef = ONE/n
        new = {}
        for w, v in layer.items():
            if degree(w) == 4:
                continue
            for j in ANGLES:
                a = {}
                for index, x in v.items():
                    loc = op(j, *index)
                    if loc is not None:
                        ix, sign = loc
                        add(a, ix, coef*sign*x)
                if a:
                    new[j, *w] = a
        for w, v in new.items():
            # Transposing on the private space reverses the private word
            # within the address exponential. On the inserted bit, physical
            # transposition of the adjoint reverses the order again.
            if reverse:
                w = w[:n][::-1]+w[n:]
            result[w] = {**result.get(w, {})}
            extend(result[w], v)
        layer = new
    return result


def addr(j, address):
    mask = 2 >> ANGLES[j][0]
    bit = int(bool(address & mask))
    target, sign = aop(j, bit)
    return address ^ ((target ^ bit)*mask), sign


def alice(j, a, i, k, l, e):
    x, sign = addr(j, a)
    return (x, i, k, l, e), sign


def conjugate(j, a, i, k, l, e):
    if ANGLES[j][0] == i:
        x, sign = aop(j, k)
        return (a, i, x, l, e), sign*(-1)**PHASE[j]


def zlift():
    z = apply_angle(apply_angle({(): kernel()}, alice, True), conjugate)
    # X = I + h_0 acts on the left after transposing the private Alice blocks.
    z.update({(0, *w): v for w, v in z.items() if degree(w) < 4})
    z.update({(j,): v for j, v in W.items()})
    return z


def inserted(j, i, r, a, b, e):
    if ANGLES[j][0] == 1-i:
        v, l = divmod(b, 4)
        target, sign = aop(j, v)
        return (i, r, a, 4*target+l, e), -sign


def physical(j, r, a, b, e):
    x, sign = addr(j, b//2)
    return (r, a, 2*x+b % 2, e), sign


def lift(z):
    actions = {}
    for j, y in Y.items():
        for (i, a, b), c in y.items():
            actions.setdefault((i, b), []).append((j, a, c))
    start = {}
    for w, data in z.items():
        row = {}
        for (a, i, k, l, e), x in data.items():
            for v in B:
                r = 2*k+v if not i else 2*v+k
                row[i, r, a, 4*v+l, e] = x
        start[w] = row
    result = start.copy()
    layer = start
    for n in (1, 2):
        new = {}
        for w, data in layer.items():
            if degree(w) > 2:
                continue
            for (i, r, a, b, e), x in data.items():
                for j, u, c in actions[i, b]:
                    add(new.setdefault((j, *w), {}), (i, r, a, u, e), c*x/n)
        require(not (result.keys() & new.keys()), "normal exponent")
        result.update(new)
        layer = new
    v = apply_angle(result, inserted)
    for w, data in v.items():
        row = {}
        for (i, r, a, b, e), x in data.items():
            add(row, (r, a, PERM[i][b], e), x)
        v[w] = row
    return apply_angle(v, physical)

R0 = S/(S*S-1)
R3 = ONE/(S*S-1)
ALPHA = (4+10*S+2*S*S)/(4*S*(S-1))
BETA = F(4)/(S-1)


def endmetric(v):
    """The positive endpoint inverse metric after eliminating both endpoint columns."""
    row = v.copy()
    for (r, a, b, e), x in v.items():
        for h in Q:
            if r == a:
                add(row, (h, h, b, e), R0*x)
                add(row, (h, b//2, 2*h+b % 2, e), R3*x)
            if r == b//2:
                add(row, (h, a, 2*h+b % 2, e), R0*x)
                add(row, (h, h, 2*a+b % 2, e), R3*x)
    return row


def charge(v):
    """Base charge plus 2I."""
    row = {}
    for (a, i, k, l, e), x in v.items():
        index = 4*k+l
        diag = (1 if index in (0, 5) else -1 if index in (1, 4) else 0)
        add(row, (a, i, k, l, e), (2+S/2+ALPHA*diag)*x)
        if index in (0, 3, 5, 7):
            u = {0: 7, 7: 0, 3: 5, 5: 3}[index]
            add(row, (a, i, u//4, u % 4, e), BETA*x)
    return row


def omega(j, v):
    out = {}
    for index, x in v.items():
        a = conjugate(j, *index)
        if a is not None:
            add(out, a[0], x*a[1])
    return out


def cyclic(w):
    return min(w[i:]+w[:i] for i in range(len(w)))


def emit(out, w, left, z, right, mul):
    # All components have the same phase. Retain the real trace after
    # identifying cyclic rotations of the word with its adjoint.
    iw = phase(z)-phase(w)
    key = w[::-1]+z
    if len(key) == 3:
        a = next(i for i in range(3) if key[i] >= 6)
        j, k, l = key[a:]+key[:a]
        if k == l and iw % 2:
            return
        if k > l:
            k, l = l, k
            iw = -iw
        key = (j, k, l)
    elif len(key) == 2:
        if iw % 2:
            return
        key = tuple(sorted(key))
    else:
        k, l = cyclic(key), cyclic(key[::-1])
        if k == l and iw % 2:
            return
        if l < k:
            iw = -iw
        key = min(k, l)
    val = sum((left[i]*right[i] for i in left.keys() & right.keys()), ZERO)
    # For an odd phase the coefficient is on Im Tr, not i times Re Tr.
    add(out, (key, iw % 2), val*mul*(1 if iw % 4 in (0, 3) else -1))


def expansion():
    z = zlift()
    out = {}
    vz = lift(z)
    print("Word vectors", len(z), len(vz), flush=True)
    group = [[(w, v) for w, v in vz.items() if degree(w) == k] for k in range(5)]
    for d in range(3):
        for a, v in group[d]:
            u = endmetric(v)
            for b, y in group[4-d]:
                emit(out, a, u, b, y, -2 if d < 2 else -1)
    # With W=0 the charge contributes only through degree two, since
    # (I+epsilon H_0)L is feasible with a fixed bit Gram up to that factor.
    for a, x in W.items():
        for b, v in z.items():
            if degree(b) == 2:
                emit(out, (a,), x, b, charge(v), 1 if b[0] in W else 2)
            if degree(b) == 1:
                q = charge(v)
                for j in ANGLES:
                    term = omega(j, q)
                    extend(term, charge(omega(j, v)), -ONE)
                    emit(out, (a,), x, (j, *b), term, 2)
    print("Nonzero trace coefficients", len(out), flush=True)
    return out


def quartic_bank():
    # Tr C_ab C_cd = (Re Tr abdc - Re Tr abcd)/2.
    graph = {}
    for i, (a, b) in enumerate(EDGES):
        for j in range(i, len(EDGES)):
            c, d = EDGES[j]
            key = lambda w: min(cyclic(w), cyclic(w[::-1]))
            u, v = key((a, b, d, c)), key((a, b, c, d))
            graph.setdefault(u, {})[v] = i, j, 2
            graph.setdefault(v, {})[u] = i, j, -2
    return graph


def matrix(out):
    n = len(PHASE)-6
    rows = [{} for _ in range(n+len(EDGES))]

    def put(a, b, x):
        i, j = min(a, b), max(a, b)
        add(rows[i], j, x if i == j else x/2)

    by = {}
    for (key, imag), val in out.items():
        if len(key) == 2:
            require(not imag, "imaginary pair")
            put(key[0]-6, key[1]-6, val)
        elif len(key) == 3:
            require(imag, ("symmetric mixed term", key, val))
            put(key[0]-6, n+EDGES.index(key[1:]), val)
        else:
            require(not imag, ("antisymmetric quartic", key, val))
            by.setdefault(tuple(sorted(key)), {})[key] = val
    graph = quartic_bank()
    for m, vals in by.items():
        require(sum(vals.values(), ZERO) == ZERO, ("commuting quartic", m))
        first = min(vals)
        for w, val in vals.items():
            if w != first:
                a, b, r = graph[w][first]
                put(n+a, n+b, r*val)
    return rows, n


DIGEST = "aa5c043760a22fdb8860b33adeace7e592acf6c76692fc3b694ffa5cb3646848"


def read(source=HERE / "quadratic.json.gz"):
    raw = source.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "coefficient file")
    data, n = json.loads(gzip.decompress(raw))
    require(len(data) == 309 and n == 294, "matrix dimension")
    result = []
    for i, row in enumerate(data):
        dest = {}
        for j, a, b, c, d in row:
            require(i <= j < len(data) and d > 0 and j not in dest, "upper triangle")
            dest[j] = F(a, b, c, d)
        result.append(dest)
    return result


def check():
    setup()
    rows, n = matrix(expansion())
    require(n == 294 and rows == read(), "collected matrix")
    print("Matched all 309 rows of the fourth-order form.")


if __name__ == "__main__":
    check()
