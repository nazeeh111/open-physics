"""Short exact decisions, including channels with sharp computational bits."""

from fractions import Fraction as Q
from itertools import combinations, product

from geometry import inside
from model import exact
from proof import pivot_test


def sum_terms(*terms):
    m = {}
    for k, a in terms:
        for i, t in a.items():
            exact.put(m, i, exact.scale(k, t))
    return m


def compose(a, b):
    m = {}
    for (i, j), z in a.items():
        for (r, t), w in b.items():
            if j == r:
                exact.put(m, (i, t), exact.times(z, w))
    return m


def commute(a, b):
    return compose(a, b) == compose(b, a)


def sharp(a):
    return compose(a, a) == a


def positive(a, n):
    # The exact matrix product is Hermitian by construction.
    r = [[0] * (2 * n) for _ in range(2 * n)]
    for (i, j), (s, t) in a.items():
        r[i][j] = r[i + n][j + n] = s
        r[i + n][j], r[i][j + n] = t, -t
    return pivot_test(r)


def traces(a, i, j):
    """Traces against Z, X and Y, on the chosen two-dimensional compression."""
    x, y = a.get((i, i), exact.Z), a.get((j, j), exact.Z)
    u, v = a.get((i, j), exact.Z), a.get((j, i), exact.Z)
    return [(x[0] - y[0], x[1] - y[1]), (u[0] + v[0], u[1] + v[1]), (v[1] - u[1], u[0] - v[0])]


def obstruction(n, bit, c, h):
    # Consider three choices of two Pauli directions and two output phases.
    # Rephasing a mixed output preserves the tested bit and the angle spectrum.
    for i, j in combinations(range(n), 2):
        end, coh = traces(bit, i, j), traces(c, i, j)
        for r, t in combinations(range(3), 2):
            p = (-end[r][0], -end[t][0])
            for k in (0, 1):
                q = (coh[r][k], coh[t][k])
                if not inside(p, q, h):
                    return i, j
    return None


def direct(data, cuts):
    n, ep, mixed = data
    eye = {(i, i): (1, 0) for i in range(n)}
    f = [m[1] for m in mixed]
    pairs = list(product(ep, f)) + list(combinations(f, 2))
    bad = [(x, y) for x, y in pairs if not commute(x, y)]
    if any(sharp(x) or sharp(y) for x, y in bad):
        return "no", "a sharp readout fails to commute with a different measurement"
    pending = bool(bad)
    for k, h in enumerate(cuts):
        if h == 1:
            continue
        bit = sum_terms(*[(1, x) for u, x in enumerate(ep) if u & (1 << k)])
        c = mixed[k][2]
        if commute(bit, c):
            # If the readout effects commute across settings, take their
            # products for the joint measurement. The other bit splits the
            # entire Choi block and only common eigenspaces are needed.
            continue
        pair = obstruction(n, bit, c, h)
        if pair is not None:
            return (
                "no",
                f"wire {k + 1} violates the qubit hull inequality on inputs {pair[0]},{pair[1]}",
            )
        if not sharp(bit):
            pending = True
            continue
        flip = sum_terms((1, c), (1, {(j, i): exact.bar(z) for (i, j), z in c.items()}))
        if not sharp(f[k]) or compose(flip, flip) != eye or not commute(bit, f[k]):
            pending = True
            continue
        z = sum_terms((1, eye), (-2, bit))
        mate = compose(flip, compose(z, flip))
        w = sum_terms((Q(1, 2), compose(z, mate)), (Q(1, 2), compose(mate, z)))
        # On [-1,1] the polynomial (1-u)(h-u) is negative exactly on (h,1).
        if not positive(compose(sum_terms((1, eye), (-1, w)), sum_terms((h, eye), (-1, w))), n):
            return "no", f"wire {k + 1} has a forbidden angle on the input"
    if pending:
        return "unknown", "the direct conditions do not decide this input"
    return "yes", "product readouts and exact angle tests"
