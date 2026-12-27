"""Independent integer replay of proposed matrix certificates.

Use the same input arrays and grid size as the formal development.
Each arithmetic operation on intervals uses unbounded Python integers.
This program gives a separate check. It is not part of the Lean kernel.
"""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from jet_reference import (UNIT, ZERO, ONE, TWO, need, coordinate, fraction,
                           raw, linear, patch, curves, mixed, rescale, check_controls)
import matrix_replay
import matrix_guides


# Seven real feature coordinates. Data are indexed before the permutation.
STD = (0, 1, 2, 3, 4, 5, 6)
REV = (1, 0, 3, 2, 4, 6, 5)
PICK = (0, 1, 4)
CELL = ((2, 4, 5), (4, 3, 6), (5, 6, 0))
DX = (1, 0, 2, 0, 1, 2, 1)
DZ = (0, 1, 0, 2, 1, 1, 2)
BN = ((0, 0), (1, 1), (0, 1), (0, 2), (1, 3), (2, 2), (3, 3), (0, 4), (1, 4), (4, 4))
BD = tuple((i, j) for i in range(5) for j in range(i, 5)) + ((0, 5), (0, 6), (1, 5), (1, 6))
FN = ((0, 0), (1, 1), (0, 1), (1, 3), (3, 3), (0, 4), (1, 4), (4, 4))
FD = ((0, 0), (0, 1), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4),
      (3, 3), (3, 4), (4, 4), (0, 6), (1, 5), (1, 6))
HALF = fraction(1, 2)
THIRD = fraction(1, 3)
C = fraction(79, 100)


class Entries(dict):
    """Sparse vectors or matrices. Keys are integers or pairs."""
    def __missing__(self, key):
        return ZERO

    def __add__(self, other):
        out = Entries(self)
        for i, v in other.items():
            out[i] = out[i]+v
        return out

    def __sub__(self, other):
        out = Entries(self)
        for i, v in other.items():
            out[i] = out[i]-v
        return out

    def scale(self, a):
        return Entries((i, a*v) for i, v in self.items())

    def include(self, i, j, term):
        self[i, j] += term
        if i != j:
            self[j, i] += term


def basis(i):
    return Entries({i: ONE})


def outer(a, b):
    return Entries(((i, j), x*y) for i, x in a.items() for j, y in b.items())


def cross(a, b):
    return (outer(a, b)+outer(b, a)).scale(HALF)


def square(v):
    return outer(v, v)


def gram(L, A):
    out = Entries()
    for i in range(3):
        for j in range(3):
            out += cross(basis(L[PICK[i]]), basis(L[PICK[j]])).scale(A[i][j])
    return out


def symmetric(a, b, c, d, e, f):
    return ((a, b, c), (b, d, e), (c, e, f))


class Moment:
    def __init__(self, p, h, offset, odd):
        self.h = h
        self.j = p[offset:offset+3]
        self.l = p[offset+3:offset+6]
        self.even = symmetric(*p[offset+6:offset+12])
        self.odd = odd

    def initial(self, L, h, mu, nu, P, Y, U, v, a):
        A, B, E, F = map(basis, L[:4])
        row = Entries((L[PICK[i]], c) for i, c in enumerate(self.j))
        start = square(B).scale(h)-(square(B).scale(mu)+cross(B, F).scale(nu)).scale(TWO)
        add = square(A).scale(P)+cross(A, E).scale(Y)+square(E).scale(U)
        odd = gram(L, self.odd).scale(v)+cross(A, row).scale((TWO*a)*THIRD)
        return start+add-(gram(L, self.even)+odd).scale(C)

    def direction(self, L, h, mu, nu, p, q, s, z, d, e, r):
        A, B, E, F = map(basis, L[:4])
        j = Entries((L[PICK[i]], c) for i, c in enumerate(self.j))
        ell = Entries((L[PICK[i]], c) for i, c in enumerate(self.l))
        v = B.scale(h)-(B.scale(mu)+F.scale(nu))-(A.scale(p)+E.scale(q))
        delta = A.scale(-z*d*self.h)+j.scale(d)+ell.scale(e)
        prod = Entries()
        for i in range(3):
            for k in range(3):
                prod[L[CELL[i][k]]] += self.odd[i][k]
        first = Entries((L[CELL[0][i]], c) for i, c in enumerate(self.j))
        return v+delta.scale(C*s)+(prod.scale(r)+first.scale(TWO*THIRD)).scale(C*HALF)


def powers(x):
    return ONE, x, raw(x, x)


def atoms(code, heads, weights, bounds, x, z):
    pos, neg = Entries(), Entries()
    theta = ZERO
    table = {}

    def switches(k, w, horizontal):
        key = k, w, horizontal
        if key not in table:
            edges = bounds[0:2] if horizontal else bounds[2:4]
            table[key] = rescale(k, w, edges, x if horizontal else z)
        return table[key]

    for head, w in zip(heads, weights, strict=True):
        need(head[0][0] == code, "atom kind")
        if code == "B":
            _, a, b, width, den, *values = head
            for forward, c in zip((True, False), w, strict=True):
                if c is None:
                    continue
                u = powers(switches(a, width, forward))
                v = powers(switches(b, width, not forward))
                scale = tuple(u[DX[i]]*v[DZ[i]] for i in STD)
                L = STD if forward else REV
                for n, (i, j) in enumerate(BN+BD):
                    if values[n]:
                        add = c*(fraction(values[n], den)*(scale[i]*scale[j]))
                        (pos if n < len(BN) else neg).include(L[i], L[j], add)
        else:
            if w is None:
                continue
            _, center, den, *values = head
            v = powers(switches(center, 0, False))
            scale = tuple(ONE*v[DZ[i]] for i in STD)
            for n, (i, j) in enumerate(FN+FD):
                if values[n]:
                    degree = DX[i]+DX[j]
                    need(degree <= 2, "unsupported first degree")
                    add = w[degree]*(fraction(values[n], den)*(scale[i]*scale[j]))
                    (pos if n < len(FN) else neg).include(i, j, add)
            theta += w[2]*(fraction(values[22], den)*v[2])
    return pos, neg, theta


def read(code, heads, box, vertices, a, b):
    X, Y = coordinate(a, True), coordinate(b, False)
    XY = raw(X, Y)
    x = linear(*box[:2], X)
    z = linear(*box[2:], Y)
    cols = list(zip(*vertices, strict=True))
    def part(i):
        return patch(X, Y, XY, cols[i])
    weights = []
    for k in range(len(heads)):
        if code == "B":
            weights.append([part(i) if any(cols[i]) else None for i in (2*k, 2*k+1)])
        else:
            ids = range(3*k, 3*k+3)
            weights.append([part(i) for i in ids] if any(any(cols[i]) for i in ids) else None)
    off = (2 if code == "B" else 3)*len(heads)
    p = [part(i) for i in range(off, len(cols))]
    return x, z, p, atoms(code, heads, weights, box, x, z)


def band(L, x):
    a, b = basis(L[0]), basis(L[2])
    return square(a).scale(ONE-x*x)-cross(a, b).scale(TWO*x)-square(b)


def charge(x, z):
    return fraction(9, 4)*((ONE+x)*(ONE+x))*((ONE+z)*(ONE+z))


def spend(L, x, z):
    return square(basis(L[4]))+square(basis(L[0])).scale(charge(x, z))


def recover(L, x, z):
    v = basis(L[4]).scale(x)+basis(L[5])
    return square(basis(L[0])).scale(charge(x, z))+square(v)


def expense(z, beta, credit, tau):
    return (square(basis(1)).scale(fraction(3, 2)*credit)-
            square(basis(4)).scale(beta)-band(REV, z).scale(tau))


def refund(z, beta, credit):
    return (square(basis(4).scale(z)+basis(6)).scale(beta)-
            square(basis(1)).scale(fraction(3, 2)*credit))


def bordered(A, dims, rows=(), heights=()):
    n = len(dims)
    need(len(rows) == len(heights), "border length")
    m = n+len(rows)
    out = [[ZERO]*m for _ in range(m)]
    for i, k in enumerate(dims):
        for j, l in enumerate(dims):
            out[i][j] = (A[k, l]+A[l, k])*HALF
    for i, (v, a) in enumerate(zip(rows, heights), n):
        out[i][i] = a
        for j, k in enumerate(dims):
            out[i][j] = out[j][i] = v[k]
    return out


def prepare(code, x, z, p, data, terms):
    N, D, theta = data
    nx, nz, nw, nr = terms
    dx, ex = curves(x, nx)
    if code != "T":
        dz, ez = curves(z, nz)
    reserve = square(basis(0))+square(basis(1))
    fine = reserve.scale(fraction(1, 10**8))
    h, k = p[0], TWO-p[0]
    if code == "B":
        def trial(L, a, b, e, f, height, i):
            m = Moment(p, height, i, symmetric(*p[i+12:i+17], ZERO))
            mu, nu = p[i+19:i+21]
            E = m.initial(L, height, mu, nu, *p[i+21:i+24], b, b)
            row = m.direction(L, height, mu, nu, p[i+17], p[i+18], a, b, e, f, ONE)
            return E, row
        a, row = trial(STD, x, z, dz, ez, h, 6)
        b, rev = trial(REV, z, x, dx, ex, k, 30)
        expenses = (band(STD, x).scale(p[2])+band(REV, z).scale(p[3])+
                    spend(STD, x, z).scale(p[4])+spend(REV, z, x).scale(p[5]))
        E = a+b-fine-expenses-N
        F = recover(STD, x, z).scale(p[4])+recover(REV, z, x).scale(p[5])
        return bordered(E, STD[:5]), bordered(E+F+D, STD, [row, rev], [h, k])

    def reverse(m, mu, nu, b, P, Y, U):
        R = mixed(z, x, nr)
        A = m.initial(REV, m.h, mu, x*nu, P, Y, U, x, ONE)
        H = m.direction(REV, m.h, mu, x*nu, z*(b+m.h*R), b, z, ONE, dx, ex, x)
        return A, H

    trace = ONE+(TWO*x)*THIRD+x*x
    overlap = (ONE+x)*(ONE+z)
    four = (0, 1, 3, 4)
    five = (*four, 6)
    if code == "T":
        m = Moment(p, ONE, 4, symmetric(*p[16:19], ZERO, ZERO, ZERO))
        A, H = reverse(m, p[19], ZERO, *p[20:24])
        w = (theta*trace+fraction(3, 2)*p[2]*(overlap*overlap)+x*x*p[1])*fraction(3, 2)
        A -= square(basis(0)).scale(w*fraction(107, 500))
        E = A+expense(z, p[2], p[1], p[3])-reserve.scale(fraction(1, 10**6))-N
        return bordered(E, four), bordered(E+refund(z, p[2], p[1])+D, five, [H], [ONE])

    need(code == "U", code)
    W = mixed(x, z, nw)
    a, g, f = D[1, 2], D[1, 5], p[2]
    forward = Moment(p, h, 8, symmetric(p[20], p[21], g*fraction(100, 79)-p[10]*THIRD,
                                      p[22], ZERO, ZERO))
    backward = Moment(p, k, 23, symmetric(*p[35:39], ZERO, ZERO))
    A, H = reverse(backward, p[42], (C*p[38])*HALF, *p[43:47])
    A += forward.initial(STD, ZERO, p[39], p[40], p[41], x*(C*p[38]), ZERO, z, z)
    q = ((p[20]+(TWO*p[8])*THIRD)*C)*HALF-a
    G = forward.direction(STD, ZERO, p[39], p[40], q+h*z*W, q, ONE, z, dz, ez, ONE)
    K = square(basis(0)).scale(fraction(9, 4)*p[4])
    E = A+expense(z, p[6], ZERO, p[7])-K-fine-N
    F = refund(z, p[6], ZERO)-cross(basis(1), G).scale(TWO)+K
    top = Entries({0: a, 1: f, 4: g})
    shift = top+Entries({2: a, 4: f, 5: g})
    small = bordered(E, four, [top], [p[3]])
    for i in range(5):
        for j in range(5):
            d = (x if i == 1 else ONE)*(x if j == 1 else ONE)
            small[i][j] = d*small[i][j]
    budget = (TWO*h)*THIRD-theta*trace-fraction(3, 2)*p[6]*(overlap*overlap)
    small[1][1] += fraction(3, 2)*budget
    large = bordered(E+F+D, five, [top, (G-shift).scale(x), H], [p[3], h-p[3], k])
    return small, large


def verify(name, data, heads, obj, terms=None):
    code = name[1]
    box, vertices = data
    need(obj["box"] == box, "mismatched coordinates")
    lengths = terms if terms is not None else (obj["terms"] if "terms" in obj else matrix_replay.truncations(name, box))
    matrix_replay.render(name, obj, lengths)
    count, margin = 0, None

    def check(tree, a, b):
        nonlocal count, margin
        if len(tree) == 3:
            axis = tree[0] == "first"
            l, h = a if axis else b
            m = (l+h)//2
            if axis:
                check(tree[1], (l, m), b)
                check(tree[2], (m, h), b)
            else:
                check(tree[1], a, (l, m))
                check(tree[2], a, (m, h))
            return
        tables = prepare(code, *read(code, heads, box, vertices, a, b), lengths)
        for i, (table, order) in enumerate(zip(tables, tree, strict=True)):
            ok, result = check_controls(table, order)
            need(ok, (name, a, b, i, result))
            margin = result if margin is None else min(margin, result)
        count += 1

    check(obj["tree"], (0, UNIT), (0, UNIT))
    need(count == obj["leaves"] and margin > 0, "incomplete matrix checks")
    return count, margin


def rows(folder, group, heads):
    data = matrix_guides.grams.read_file(folder / "tiles" / (group+".gz"))
    need(data["kind"] == group[0], "kind")
    return data["rectangles"], [heads[name] for name in data["atoms"]]


def run(folder, guides, groups, limit):
    matrix_guides.validate_inputs(folder)
    heads = matrix_guides.data_headers(folder)
    total = leaves = 0
    for group in groups:
        records, labels = rows(folder, group, heads)
        minimum = None
        for index, entry in enumerate(records[:limit]):
            if index % 16 == 0:
                obj = json.loads((guides / f"{group}.{index+1}.json").read_text())
            name = f"r{group}_{index+1:04d}"
            count, m = verify(name, entry, labels, obj["entries"][name])
            total += 1
            leaves += count
            minimum = m if minimum is None else min(minimum, m)
        print(f"{group}: {total} entries, {leaves} leaves, group minimum {minimum}", flush=True)
    print("Checked", total, "rectangles and", 18*leaves, "interval control matrices.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guides", type=Path)
    parser.add_argument("--group")
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    folder = matrix_guides.COVER
    groups = [f.stem for f in sorted((folder/"tiles").glob("*.gz"))]
    if args.group:
        need(args.group in groups, "unknown group")
        groups = [args.group]
    if args.limit is not None:
        need(args.limit > 0, "nonpositive limit")
    run(folder, args.guides, groups, args.limit)
