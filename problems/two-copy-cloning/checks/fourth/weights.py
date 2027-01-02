"""No gain from coupling inequivalent weights in the free gate coefficient.

The calculation is in Q(s). It proves positivity for every positive ratio
using a quadratic matrix polynomial, successive endpoint reductions and six
adjacent sectors in the nonnegative quadrant.
"""
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("base.py")))
red, lib = base["red"], base["lib"]
F, ONE, ZERO = lib["F"], lib["ONE"], lib["ZERO"]
add, dot, require = lib["add"], base["dot"], lib["require"]
RANK = 299
PRICE = F(3, 0, 0, 5)


def image(z, y=None):
    """Apply the base sum map, optionally with an input change y before each gate."""
    out = {}
    for (a, i, k, l, e), c in z.items():
        for v in range(2):
            r = v*2+k if i else k*2+v
            u = 4*v+l
            if y is None:
                add(out, (r, a, lib["PERM"][i][u], e), c)
            else:
                for (j, w, h), b in y.items():
                    if i == j and h == u:
                        add(out, (r, a, lib["PERM"][i][w], e), c*b)
    return out


def cross(y, z):
    # transpose(y) @ z on the two branches
    d = {}
    for (i, r, u), v in y.items():
        for (j, s, w), f in z.items():
            if j == i and r == s:
                add(d, (i, u, w), v*f)
    return d


def symmetric(m, i, j, x):
    add(m[i], j, x)
    if i != j:
        add(m[j], i, x)


def gram_blocks():
    """Single orientation, before weighting. All phases have been removed."""
    lib["setup"]()
    k = lib["kernel"]()
    col = {j-6: v for j, v in lib["W"].items()}
    phase = lib["PHASE"][6:]
    for w, row in lib["zlift"]().items():
        if len(w) == 1 and 1 <= w[0] <= 5:
            col[293+w[0]] = {u: x*2 for u, x in row.items()}
    phase.extend(1+lib["PHASE"][j] for j in range(1, 6))
    gate = {j-6: v for j, v in lib["Y"].items()}
    require(set(col).isdisjoint(gate) and set(col) | set(gate) == set(range(RANK)), "partition")
    raw = {j: image(row) for j, row in col.items()}
    raw.update({j: image(k, v) for j, v in gate.items()})
    tk = lib["endmetric"](image(k))
    first, penalty = [[{} for _ in phase] for _ in range(2)]
    for i, row in col.items():
        t = lib["endmetric"](raw[i])
        z = lib["charge"](row)
        res = {idx: x for idx, x in row.items() if idx[3] == 3 and 2*idx[0]+idx[4] in (1, 6)}
        for j, v in col.items():
            if i <= j:
                symmetric(first, i, j, dot(z, v)-dot(t, raw[j]))
                symmetric(penalty, i, j, dot(res, v))
    for i, row in gate.items():
        t = lib["endmetric"](raw[i])
        for j, v in gate.items():
            if i <= j:
                a = dot(tk, image(k, cross(row, v)))
                require(a == dot(tk, image(k, cross(v, row))), "symmetric first variation")
                symmetric(first, i, j, a-dot(t, raw[j]))
    return first, penalty, phase, gate


def polynomial():
    first, penalty, phase, gate = gram_blocks()
    # The equal-weight term, twice the scalar trace form on the off-block pair.
    mid = [{} for _ in phase]
    for i, row in enumerate(lib["read"]()[:RANK]):
        for j, v in row.items():
            if j >= RANK:
                continue
            require((phase[i]-phase[j]) % 2 == 0, "real after phase change")
            symmetric(mid, i, j, (2 if (phase[i]-phase[j]) % 4 == 0 else -2)*v)
    a, c = [[{} for _ in phase] for _ in range(2)]
    for i, row in enumerate(first):
        for j in row.keys() | penalty[i].keys():
            require((i in gate) == (j in gate), "endpoint type")
            orientation = (-1)**(phase[i]+phase[j])
            d = row.get(j, ZERO)
            add(mid[i], j, -(1+orientation)*d)
            value = d-PRICE*penalty[i].get(j, ZERO)
            add(a[i], j, value if i in gate else orientation*value)
            add(c[i], j, orientation*value if i in gate else value)
    for i, row in enumerate(mid):
        require(all((i in gate) != (j in gate) for j in row), "only mixed terms remain")
    return a, mid, c


def symmetry(m):
    require(all(m[j].get(i) == x for i, row in enumerate(m) for j, x in row.items()),
            "symmetric matrix")


def substitute(m, rows):
    # Replace the old variables by the expressions in rows.
    out = [{} for _ in m]
    for i, row in enumerate(m):
        for j, value in row.items():
            for r, x in rows[i].items():
                for s, y in rows[j].items():
                    add(out[r], s, value*x*y)
    symmetry(out)
    return out


def cut(m, keys):
    ids = {v: j for j, v in enumerate(keys)}
    return [{ids[j]: x for j, x in m[k].items() if j in ids} for k in keys]


def peel(poly):
    """Eliminate ker A in A+tB+t^2 C for t>0, retaining a quadratic."""
    a, b, c = poly
    null, piv = lib["null"](a, len(a), with_pivots=True)
    if not null:
        return poly, 0, 0
    free = sorted(set(range(len(a)))-piv)
    keep = sorted(piv)
    rows = [{j: ONE} if j in piv else {} for j in range(len(a))]
    for i, vec in zip(free, null, strict=True):
        for j, x in vec.items():
            require(j in piv or (i == j and x == ONE), "null basis")
            rows[j][i] = x
        require(rows[i] == {i: ONE}, "invertible completion")
    a, b, c = (substitute(m, rows) for m in poly)
    require(not any(a[i] for i in free), "kernel columns")
    require(not any(cut(b, free)), "linear term on kernel")
    zeros = 0
    for i in free:
        p = c[i].pop(i, ZERO)
        if p == ZERO:
            require(not b[i] and not c[i], "uncoupled zero pivot")
            zeros += 1
            continue
        require(p.sign() == 1, "positive quadratic pivot")
        inv = p.inverse()
        rest = sorted(b[i].keys() | c[i].keys())
        for j in rest:
            b[j].pop(i, None)
            c[j].pop(i, None)
        for u, v, m in [(b, b, a), (b, c, b), (c, b, b), (c, c, c)]:
            for j, x in u[i].items():
                q = -x*inv
                for k, y in v[i].items():
                    add(m[j], k, q*y)
        b[i].clear()
        c[i].clear()
    for m in (a, b, c):
        symmetry(m)
    return tuple(cut(m, keep) for m in (a, b, c)), len(free), zeros


def positive(poly, weights):
    m = [{} for _ in poly[0]]
    for block, k in zip(poly, weights, strict=True):
        for i, row in enumerate(block):
            for j, x in row.items():
                if j >= i:
                    add(m[i], j, x*k)
    require(red["eliminate"](m, len(m))[1] == len(m), "strictly positive coefficient")


def proof(n=6):
    poly = polynomial()
    for m in poly:
        symmetry(m)
    print("Off-diagonal variables", len(poly[0]))
    summary = []
    while poly[0]:
        left = len(poly[0])
        for reverse in (False, True):
            if reverse:
                poly = poly[::-1]
            poly, eliminated, zero = peel(poly)
            if reverse:
                poly = poly[::-1]
            if eliminated:
                summary.append((eliminated, zero))
                print("At", "infinity" if reverse else "zero", "eliminated", eliminated,
                      "including", zero, "zero rows. Remaining", len(poly[0]))
        if left == len(poly[0]):
            break
    require(summary == [(101, 17), (84, 12), (22, 22)] and len(poly[0]) == 92,
            "endpoint ranks")
    require(n > 0, "positive subdivision")
    for j in range(n+1):
        u, v = n-j, j
        positive(poly, (u*u, u*v, v*v))
        if j:
            positive(poly, (2*u*(u+1), u*(v-1)+v*(u+1), 2*v*(v-1)))
    print("Verified all", 2*n+1, "ray and mixed coefficients. Price at least 3/5.")


if __name__ == "__main__":
    proof()
