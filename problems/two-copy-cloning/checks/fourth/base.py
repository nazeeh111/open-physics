"""Exact base gap, marginal rank and price of the unused bit imbalance."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

red = run_path(str(Path(__file__).with_name("reduce.py")))
lib = red["lib"]
add, eliminate, dense = (red[k] for k in ("add", "eliminate", "dense"))
F, S, t, ZERO, ONE, require = (red[k] for k in ("F", "S", "t", "ZERO", "ONE", "require"))
B, Q, OCC, PERM = (lib[k] for k in ("B", "Q", "OCC", "PERM"))
SIGMA = 4+2*t*t
DSTAR = SIGMA+F(64)/((S-1)*(S-1))


def marginal_rank():
    # The first three columns are X,Y,Z on the kernel labels. For the
    # other five, the variable is [H_j,rho]/i in the marginal derivative.
    columns = []
    for idx in range(8):
        row = {}
        for i, r, c in product(B, OCC, OCC):
            k, l = divmod(r, 4)
            h, m = divmod(c, 4)
            a, e = divmod(PERM[1-i][r], 2)
            b, g = divmod(PERM[1-i][c], 2)
            v = 0
            if idx < 3:
                if a == b:
                    v = [int(e != g), e-g, int(e == g)*(1-2*e)][idx]
                im = int(idx == 1)
            else:
                j = idx-2
                im = 1-lib["PHASE"][j]
                x, sign = lib["addr"](j, a)
                if e == g and x == b:
                    v += sign
                if i == lib["ANGLES"][j][0] and l == m:
                    x, sign = lib["aop"](j, h)
                    if x == k:
                        v += sign*(-1)**lib["PHASE"][j]
                v *= 1 if im else -1
            key = i, k if k != h else 0, h if h != k else 0, l, m, im
            add(row, key, F(v*(-1 if k == h == 1 else 1)))
        columns.append(row)
    eq = {label: {k: col[label] for k, col in enumerate(columns) if label in col}
          for label in sorted({x for col in columns for x in col})}
    require(not lib["null"](eq.values(), 8), "eight marginal columns")
    # Explicit inversion used in the proof (0=p, 1=q).
    checks = {(0, 0, 1, 1, 2, 0): {0: 1}, (0, 0, 1, 1, 2, 1): {1: 1},
              (0, 0, 1, 2, 2, 0): {3: 1}, (0, 0, 1, 2, 2, 1): {4: 1},
              (0, 0, 1, 0, 2, 0): {6: -1}, (0, 0, 1, 0, 2, 1): {7: -1},
              (0, 0, 0, 2, 2, 0): {2: -2, 5: 4}, (1, 0, 0, 2, 2, 0): {2: -2, 5: -2}}
    require(all(eq[v] == w for v, w in checks.items()), "eight stated entries")
    return eq


def dot(a, b):
    return sum((a[k]*b[k] for k in a.keys() & b.keys()), ZERO)


def gram():
    labels = sorted(product(Q, B, B, Q), key=lambda v: (v[-1] == 3, v))
    k = lib["kernel"]()
    pre = [{j: k[(*x, e)] for j, x in enumerate(labels) if (*x, e) in k} for e in B]
    require(dot(*pre) == ZERO and all(dot(u, u) == SIGMA for u in pre), "kernel norm")
    alpha = [ONE, ONE, t, ZERO]
    for a, i, k0, l, e in lib["STATES"]:
        wanted = alpha[l]*int(PERM[1-i][4*k0+l] == 2*a+e)
        require(k.get((a, i, k0, l, e), ZERO) == wanted, "canonical flattening")
    raw = []
    for a, i, r, l in labels:
        raw.append({(2*r+v if not i else 2*v+r, a, PERM[i][4*v+l], 0): ONE for v in B})
    for e in B:
        left, right = {}, {}
        for j, c in pre[e].items():
            for r, a, b, _ in raw[j]:
                if r == a:
                    add(left, b, c)
                if r == b//2:
                    add(right, 2*a+b % 2, c)
        require(left == right == {7*e: F(4)}, "two endpoint derivatives")
    rows = [{} for _ in labels]
    for j, x in enumerate(labels):
        image = lib["endmetric"](raw[j])
        z = lib["charge"]({(*x, 0): ONE})
        for h, y in enumerate(labels):
            u = z.get((*y, 0), ZERO)-dot(raw[h], image)
            if h >= j:
                add(rows[j], h, u)
            else:
                require(rows[h].get(j, ZERO) == u, "self-adjoint slack")
    full = dense(rows)
    for i, row in enumerate(full):
        for v in pre:
            require(dot(dict(enumerate(row)), v) == ZERO, "base kernel")
    trial = [r.copy() for r in rows]
    for i in range(64):
        add(trial[i], i, F(-1, 0, 0, 10))
        for v in pre:
            if i in v:
                for j in v:
                    if i <= j:
                        add(trial[i], j, v[i]*v[j]/SIGMA)
    require(eliminate(trial, 64)[1] == 64, "base complement gap")
    small, rank, _ = eliminate(rows, 48)
    require(rank == 46, "occupied rank")
    return [x[:3] for x in labels[48:]], dense(small)


def restrict(m, cols):
    def entry(u, v):
        return sum((m[i][j]*a*b for i, a in u.items() for j, b in v.items()), ZERO)
    return [[entry(u, v) for v in cols] for u in cols]


def positive(m):
    n = len(m)
    rows = [{j: x for j, x in enumerate(v) if j >= i and x != ZERO} for i, v in enumerate(m)]
    require(eliminate(rows, n)[1] == n, "strict positivity")


def pencil():
    labels, g = gram()
    sign = [1-2*k for a, i, k in labels]
    flip = [labels.index((3-a, i, 1-k)) for a, i, k in labels]
    require(all(g[flip[i]][flip[j]] == g[i][j] and sign[flip[i]] == -sign[i]
                for i, j in product(range(16), repeat=2)), "opposite signs")

    # Build a basis for the three-dimensional reducing subspace,
    # its opposite parity, and the untouched standard vectors.
    pairs = [((0, 0, 0), (0, 1, 0)), ((1, 0, 1), (2, 1, 1)),
             ((1, 1, 1), (2, 0, 1))]
    r = [{labels.index(u): 1, labels.index(v): 1} for u, v in pairs]
    other = [{labels.index(u): 1, labels.index(v): -1} for u, v in pairs]
    other += [{j: 1} for j in range(16) if all(j not in w for w in r)]
    require(len(other) == 13, "complement")
    h = restrict(g, r+other)
    require(all(h[i][j] == ZERO for i in range(3) for j in range(3, 16)), "reduction")
    m = [[x/2 for x in v[:3]] for v in h[:3]]

    require([m[i][j] for i in range(3) for j in range(i, 3)] ==
            [F(14, 3, -1, 4), ZERO, F(18, 1, -1, 8),
             F(13053, 1255, 5, 8574), F(-14798, 639, -43, 11432),
             F(139430, 10379, -4035, 45728)], "stated price matrix")

    def at(num):
        return [[x-F(sign[i]*num, 0, 0, 1000) if i == j else x
                 for j, x in enumerate(row)] for i, row in enumerate(g)]

    positive(at(528))
    positive(restrict(at(529), other))
    require(poly(m, F(529, 0, 0, 1000)).sign() < 0, "price upper")
    return m


def poly(m, x):
    a, b, c = m[0]
    _, d, e = m[1]
    f = m[2][2]
    return (a-x)*((d+x)*(f+x)-e*e)-b*b*(f+x)+2*b*c*e-c*c*(d+x)


def bracket(m, bits=80):
    a, b = Fraction(528, 1000), Fraction(529, 1000)
    for _ in range(bits):
        c = (a+b)/2
        v = poly(m, F(c.numerator, 0, 0, c.denominator)).sign()
        if v > 0:
            a = c
        elif v < 0:
            b = c
        else:
            return c, c
    return a, b


if __name__ == "__main__":
    marginal_rank()
    data = pencil()
    print("Marginal rank 8, base rank 62, complement gap above 1/10.")
    for row in data:
        print(row)
    print("Price bracket", *bracket(data))
    print("Score conversion factor per copy", 16*DSTAR)
