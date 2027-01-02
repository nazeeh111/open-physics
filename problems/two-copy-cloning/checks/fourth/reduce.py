"""Eliminate the ordinary variations in the fourth-order comparison.

Use exact arithmetic in Q(s). The retained coordinates are either the
fifteen commutators alone or the sixteen unused entries followed by them.
"""
from itertools import product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
lib = run_path(str(HERE / "series.py"))
F, S, t = (lib[x] for x in ("F", "S", "t"))
ZERO, ONE = lib["ZERO"], lib["ONE"]
EDGES = lib["EDGES"]
add, extend, require = (lib[x] for x in ("add", "extend", "require"))


def matrix_entry(rows, i, j):
    return rows[min(i, j)].get(max(i, j), ZERO)


def reorder(rows, keys):
    ids = {k: i for i, k in enumerate(keys)}
    require(len(ids) == len(keys), "duplicate coordinate")
    result = [{} for _ in keys]
    for k in keys:
        for l, v in rows[k].items():
            if l in ids:
                i, j = sorted((ids[k], ids[l]))
                result[i][j] = v
    return result


def eliminate(rows, n):
    """Return (minimum quadratic form, rank, minimizing coordinate map).

    The rows are sparse upper triangles. A zero pivot must have zero row.
    The change giving the minimum is obtained by reverse substitution,
    with all zero-row coordinates chosen to be zero.
    """
    pivots = []
    for i in range(n):
        p = rows[i].pop(i, ZERO)
        if p == ZERO:
            require(not rows[i], ("inconsistent zero pivot", i))
            continue
        require(p.sign() > 0, ("negative pivot", i))
        inv = p.inverse()
        ids = sorted(rows[i])
        rule = {}
        for a, j in enumerate(ids):
            c = -inv*rows[i][j]
            rule[j] = c
            for k in ids[a:]:
                add(rows[j], k, c*rows[i][k])
        pivots.append((i, rule))
        rows[i].clear()
    sol = {i: {i-n: ONE} for i in range(n, len(rows))}
    for i, rule in reversed(pivots):
        z = {}
        for j, c in rule.items():
            extend(z, sol.get(j, {}), c)
        sol[i] = z
    return reorder(rows, range(n, len(rows))), len(pivots), sol


def dense(rows):
    return [[matrix_entry(rows, i, j) for j in range(len(rows))] for i in range(len(rows))]


def jacobi(m):
    # These changes of representative vanish on commutator traces.
    for a, b, c, d, r in [(0, 1, 2, 3, 10), (1, 2, 4, 5, -22)]:
        for left, right, k in [((a, b), (c, d), r),
                               ((a, c), (b, d), -r),
                               ((a, d), (b, c), r)]:
            i, j = EDGES.index(left), EDGES.index(right)
            m[i][j] += k
            m[j][i] += k


def unused():
    """Coordinates labelled by branch, inserted bit, unused column and phase."""
    lib["setup"]()
    result = {}
    for j, terms in lib["W"].items():
        for (a, i, k, l, e), x in terms.items():
            addr = 2*a+e
            if l == 3 and addr in (1, 6):
                require(len(terms) == 1 and x == ONE, "free coordinate")
                result[i, k, int(addr == 6), lib["PHASE"][j]] = j-6
    labels = list(product(range(2), repeat=4))
    require(len(result) == 16, "unused coordinates")
    return labels, [result[k] for k in labels]


def constants(free):
    # Scale of the unused target and cost in the signal directions.
    a = F(-398, 93, -1, 503) if free else F(-126, 73, -9, 188)
    l = F(100, 10, -3, 22) if free else F(122, 21, -3, 44)
    return a, l


def reduce(free):
    n = 294 if free else 166
    labels, u = unused()
    src = lib["read"]()
    keep = [i for i in range(n) if i not in u]+u+list(range(294, 309))
    small, rank, _ = eliminate(reorder(src, keep), n-16)
    require(rank == (227 if free else 145), "first rank")
    # The remaining 16 by 16 block dominates (3/5) I and acts by
    # lambda on the two diagonal slots with opposite branch signs.
    a, lam = constants(free)
    h = reorder(small, range(16))
    for k, phase in product(range(2), repeat=2):
        r, s = (labels.index((i, k, k, phase)) for i in (0, 1))
        for j in range(16):
            require(matrix_entry(h, j, r)-matrix_entry(h, j, s) ==
                    lam*(int(j == r)-int(j == s)), "signal eigenvalue")
    for i in range(16):
        add(h[i], i, F(-3, 0, 0, 5))
    require(eliminate(h, 16)[1] == 16, "other directions")
    residual, r, changes = eliminate(small, 16)
    require(r == 16, "second rank")
    for n0, (i, k, slot, phase) in enumerate(labels):
        want = {}
        if k == slot:
            # N = C15+C24 + i(C14-C25). The second entry is -N*.
            sign = (-1)**(i+k*(1-phase))
            if phase:
                want = {EDGES.index((1, 4)): sign*a, EDGES.index((2, 5)): -sign*a}
            else:
                want = {EDGES.index((1, 5)): sign*a, EDGES.index((2, 4)): sign*a}
        require(changes[n0] == want, ("unused solution", n0))
    m = dense(residual)
    jacobi(m)
    if free:
        for i, row in enumerate(m):
            g = row[i]-sum((x*x.sign() for j, x in enumerate(row) if j != i), ZERO)
            require((g-3).sign() > 0, ("Jacobi-adjusted margin", i))
    top = [{j: m[i][j] for j in range(i, 5) if m[i][j] != ZERO} for i in range(5)]
    require(eliminate(top, 5)[1] == 5, "positive amplitude block")
    # No amplitude response can reduce a single active pair.
    for k, (i, j) in enumerate(EDGES[5:], 5):
        require(m[i-1][k] == m[j-1][k] == ZERO, ("two directions", i, j))
        if (i, j) in ((1, 2), (4, 5)):
            require(m[k][k] == F(-8838, -963, 513), "same-site diagonal")
        if i in (1, 2) and j in (4, 5):
            want = (F(-694210884, -75025764, 40947232, 1819351) if free else
                    F(-38900563102, -4098403849, 2251248517, 45939962))
            require(m[k][k] == want, "cross-site diagonal")
    return m


def encode(x):
    return [x.a, x.b, x.c, x.d]


def coded(free):
    m = reduce(free)
    a, lam = constants(free)
    return {"alpha": encode(a), "lambda": encode(lam), "matrix": [
        [i, j, encode(m[i][j])] for i in range(15) for j in range(i, 15)
        if m[i][j] != ZERO]}


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    options = parser.parse_args()
    result = {"edges": EDGES, "fixed": coded(False), "free": coded(True)}
    if options.json:
        print(json.dumps(result, indent=2))
    else:
        print("Checked both eliminations, the 16 unused coordinates and both elimination ranks.")
        print("All 15 adjusted diagonal margins exceed 3 after optimizing the gates.")
        print("Exact diagonals are [a,b,c,d] for (a+b*s+c*s^2)/d.")
        for k in ("fixed", "free"):
            for i, j, row in result[k]["matrix"]:
                if i == j and EDGES[i][0] > 0:
                    print(k, EDGES[i], row)
