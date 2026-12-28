"""Small exact Laurent polynomials and rational subspaces.

The first three indeterminates are positive probability coordinates.
The last three stand for nonzero phases. No floating-point operations.
"""

from math import gcd, lcm

ONE = (0, 0, 0, 0, 0, 0)
POSITIONS = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))


def check(ok, why):
    if not ok:
        raise ValueError(why)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def term(a=1, e=ONE):
    return {e: a} if a else {}


def add(p, q, scale=1, shift=ONE):
    for index, a in q.items():
        key = plus(index, shift) if shift != ONE else index
        b = p.get(key, 0) + scale * a
        if b:
            p[key] = b
        else:
            p.pop(key, None)


def mul(a, b):
    v = {}
    for k, x in a.items():
        add(v, b, x, k)
    return v


def exact_quotient(a, b):
    """Try division in the polynomial ring. Return None on a remainder."""
    check(b, "empty divisor")
    r, q = a.copy(), {}
    i = max(b)
    while r:
        j = max(r)
        h = minus(j, i)
        if min(h) < 0 or r[j] % b[i]:
            return None
        c = r[j] // b[i]
        q[h] = c
        add(r, b, -c, h)
    return q


def content(row):
    """Divide out common integer content and the smallest Laurent powers."""
    keys = {k for p in row for k in p}
    if not keys:
        return row
    offset = tuple(map(min, zip(*keys)))
    d = gcd(*(x for p in row for x in p.values()))
    return [{minus(k, offset): v // d for k, v in p.items()} for p in row]


def simplify(row, positive):
    """Every further divisor here is known to be strictly positive."""
    if not any(row):
        return row
    row = content(row)
    for p in positive:
        if len(p) < 2:
            continue
        while True:
            q = [exact_quotient(y, p) for y in row]
            if None in q:
                break
            row = q
    return row


def unit(p, positive):
    """Sufficient tests for a nonvanishing value on the parameter domain."""
    if not p:
        return False
    q = simplify([p], positive)[0]
    if len(q) == 1:
        return True
    if all(k[3:] == (0, 0, 0) for k in q):
        return min(q.values()) > 0 or max(q.values()) < 0
    if all(k[:3] == (0, 0, 0) for k in q):
        magnitudes = list(map(abs, q.values()))
        return 2 * max(magnitudes) > sum(magnitudes)
    return False


def nullspace(rows):
    """The four-column input is an integer-scaled reduced echelon matrix."""
    pivots = {}
    for r in rows:
        check(len(r) == 4 and any(r), "relation")
        k = next(j for j, x in enumerate(r) if x)
        check(k not in pivots and r[k] > 0, "pivot")
        pivots[k] = r
    check(all(not a[j] for i, a in pivots.items() for j in pivots if i != j), "echelon")
    basis = []
    for k in range(4):
        if k in pivots:
            continue
        d = lcm(*(r[i] for i, r in pivots.items() if r[k]))
        v = [0] * 4
        v[k] = d
        for i, r in pivots.items():
            if r[k]:
                v[i] = -r[k] * (d // r[i])
        check(all(sum(a * b for a, b in zip(v, u)) == 0 for u in rows), "null vector")
        basis.append(v)
    return basis


def probability_forms(rows):
    """Use free coordinates and set p_0 to a known positive constant."""
    basis = nullspace(rows)
    q = next(b for b in basis if b[0])
    n = abs(q[0])
    # If p_0 has a unique nonzero coefficient, q[0] must be positive.
    # With several coefficients, eliminate just the one on q.
    fixed = [v if q[0] > 0 else -v for v in q]
    out = [term(v) for v in fixed]
    directions = []
    for b in basis:
        if b is q:
            continue
        direction = [n * x - b[0] * z for x, z in zip(b, fixed)]
        directions.append(direction)
    for e, v in zip(POSITIONS[:3], directions):
        for j, x in enumerate(v):
            if x:
                out[j][e] = x
    check(out[0] == term(n), "normalization")
    for e in POSITIONS[: len(directions)]:
        check(any(len(w) == 1 and w.get(e, 0) > 0 for w in out), "positive coordinate")
    for a in rows:
        h = {}
        for d, p in zip(a, out):
            add(h, p, d)
        check(not h, "probability parametrization")
    return out


def phase_forms(rows):
    """Each component is a signed phase. The first phase may be fixed to 1."""
    basis = nullspace(rows)
    check(all(sum(abs(x) for x in col) == 1 for col in zip(*basis)), "phase partition")
    q = next(b for b in basis if b[0])
    other = [b for b in basis if b is not q]
    t = [term(v * q[0]) for v in q]
    for e, b in zip(POSITIONS[3:], other):
        for j, v in enumerate(b):
            if v:
                t[j] = term(v, e)
    check(t[0] == term(), "first phase")
    return t


def determinant(matrix):
    """Expansion by the sparsest row, used only on small matrices."""
    n = len(matrix)
    if n == 0:
        return term()
    check(all(len(a) == n for a in matrix), "determinant shape")
    i = min(range(n), key=lambda j: sum(map(bool, matrix[j])))
    out = {}
    for j, a in enumerate(matrix[i]):
        if a:
            m = [v[:j] + v[j + 1 :] for k, v in enumerate(matrix) if k != i]
            add(out, mul(a, determinant(m)), (-1) ** (i + j))
    return out


def dot(a, b):
    y = {}
    for p, q in zip(a, b, strict=True):
        for k, v in p.items():
            add(y, q, v, k)
    return y


def parametrize(rows, positive):
    """Eliminate only monomial pivots.

    The input is not assumed to have constant rank. Returned columns span a
    superspace of the kernel. Retain every unused condition after substitution.
    Return also a list of original rows and pivot columns for separate checks.
    """
    n = len(rows[0])
    free = set(range(n))
    active = {i: simplify(a, positive) for i, a in enumerate(rows)}
    solved, choices = {}, []
    while active:
        options = (
            (
                sum(map(len, a)),
                next(iter(a[j])) != ONE,
                abs(next(iter(a[j].values()))),
                i,
                j,
            )
            for i, a in active.items()
            for j in free
            if len(a[j]) == 1
        )
        pick = min(options, default=None)
        if pick is None:
            break
        i, j = pick[-2:]
        choices.append((i, j))
        v = active.pop(i)
        free.remove(j)
        k, d = next(iter(v[j].items()))
        for table in (active, solved):
            for key, w in table.items():
                if not w[j]:
                    continue
                y = []
                for col in range(n):
                    z = {}
                    add(z, w[col], d, k)
                    for h, x in w[j].items():
                        add(z, v[col], -x, h)
                    y.append(z)
                check(not y[j], "substitution")
                table[key] = simplify(y, positive)
        solved[j] = v
    columns = []
    for i in sorted(free):
        pivot_list = [(j, next(iter(v[j].items()))) for j, v in solved.items() if v[i]]
        v = [{} for _ in range(n)]
        degree, factor = ONE, 1
        for _, (e, b) in pivot_list:
            degree = plus(degree, e)
            factor *= b
        v[i] = term(factor, degree)
        for j, (e, b) in pivot_list:
            add(v[j], solved[j][i], -(factor // b), minus(degree, e))
        v = simplify(v, positive)
        check(len(v[i]) == 1 and all(not v[q] for q in free if q != i), "free columns")
        for j, _ in choices:
            check(not dot(rows[j], v), "pivot equations")
        columns.append(v)
    return columns, choices
