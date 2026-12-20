"""Exact finite checks for shrinking-probes.tex. Python 3 standard library.

Use rectangular Z/2 Wilson tori with one spatial vertex. The three
spatial links are independent periodic Ising chains after integration
of the temporal links. No continuum or simple-group estimate is tested.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, prod

SPINS = (-1, 1)
TRANSFER = ((2, 1), (1, 2))


def multiply(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def powers(steps):
    p = [((1, 0), (0, 1))]
    for _ in range(steps):
        p.append(multiply(p[-1], TRANSFER))
    return p


def centered(c, t, w):
    return c[t-w] - 2*c[t] + c[t+w]


def widths():
    """Trace evaluated by spin sums versus the two transfer eigenvalues."""
    n = 96
    ts = powers(n)
    z = ts[n][0][0] + ts[n][1][1]
    assert z == 3**n + 1
    c = {}
    for lag in range(n-3):
        j = lag + 4  # insert link at time 2 and its reflected copy at -2
        c[lag] = Q(sum(SPINS[u]*SPINS[v]*ts[j][u][v]*ts[n-j][v][u]
                       for u, v in product(range(2), repeat=2)), z)
        assert c[lag] == Q(3**j + 3**(n-j), z)
    trials = unmatched = positive_slope = 0
    for t in range(12, 79):
        left = 3*(t//3)
        right = left + 3
        fraction = Q(t-left, 3)
        for w in range(3, 10):
            smaller = centered(c, t, 3)
            larger = centered(c, t, 9)
            upper = ((1-fraction)*centered(c, left, 9) +
                     fraction*centered(c, right, 9))
            successor = centered(c, right+3, 3)
            endpoint = centered(c, right, 3)
            lower = endpoint + (1-fraction)*(endpoint-successor)
            assert lower <= smaller <= centered(c, t, w) <= larger <= upper
            assert 0 < smaller
            trials += 1
            unmatched += int(t % 3 != 0 and w % 3 != 0)
            positive_slope += int(endpoint < successor)
    assert unmatched and positive_slope
    return trials, unmatched, positive_slope


def interpolation():
    """Check the rounding, amplification and Cauchy remainder on a resolvent."""
    rho = Q(1, 2)
    count = 0
    for n in (4, 8, 16, 32):
        step = Q(1, 1024*n)
        nodes = [step*ceil(i*rho/(16*(n-1)*step)) for i in range(n)]
        assert all(0 <= u <= rho/8 for u in nodes)
        assert all(y-x >= rho/(32*n) for x, y in zip(nodes, nodes[1:]))
        for t in (Q(-1, 16), Q(-1, 41), Q(1, 1000), Q(1, 16)):
            coeffs = [prod((t-v)/(u-v) for v in nodes if v != u)
                      for u in nodes]
            amplification = sum(map(abs, coeffs))
            assert 1 <= amplification <= 64**n
            assert sum(coeffs) == 1
            estimate = sum(a/(1-x) for x, a in zip(nodes, coeffs))
            remainder = 1/(1-t) - estimate
            assert remainder == prod((t-u)/(1-u) for u in nodes)/(1-t)
            assert abs(remainder) <= 4*Q(2, 7)**n
            count += 1
    return count


def local_projections():
    """Sum the full law on hidden and observed signs without sampling."""
    n = 8
    words = list(product(SPINS, repeat=n))
    positions = (0, 2, 4)
    subsets = [tuple(i for j, i in enumerate(positions) if mask & (1 << j))
               for mask in range(1 << len(positions))]
    p = powers(3)[3]
    hidden = {x: prod(p[int(u == 1)][int(v == 1)]
                      for u, v in zip(x, x[1:]+x[:1])) for x in words}
    assert sum(hidden.values()) == 3**(3*n) + 1
    joint = {x: {v: h*3**sum(u == y for u, y in zip(x, v))
                 for v in words} for x, h in hidden.items()}
    for x in words:
        assert sum(joint[x].values()) == 4**n*hidden[x]
    numerator = {}
    for a in subsets:
        marked = [(joint[x], prod(x[i] for i in a)) for x in words]
        numerator[a] = {v: sum(weights[v]*sign for weights, sign in marked)
                        for v in words}
    den = numerator[()]
    z = sum(den.values())
    assert z == 4**n*sum(hidden.values())
    posterior = {a: {v: Q(q, den[v]) for v, q in b.items()}
                 for a, b in numerator.items()}

    def observed(f):
        return sum(den[v]*f(v) for v in words)/Q(z)

    def window(v, i):
        return v[i-1], v[i], v[(i+1) % n]

    # Independent verification of the posterior by a product of marked
    # transfer matrices. The (1+t_i*x_i) variables are square-zero.
    def product_check(v):
        cells = {(): ((1, 0), (0, 1))}
        for j in range(n):
            before = cells
            factor = tuple(tuple(p[u][w]*(3 if SPINS[u] == v[j] else 1)
                                 for w in range(2)) for u in range(2))
            cells = {a: multiply(mat, factor) for a, mat in cells.items()}
            if j in positions:
                signed = ((-factor[0][0], -factor[0][1]), factor[1])
                # Add the coefficient with j marked using the same input.
                for a, mat in before.items():
                    cells[a+(j,)] = multiply(mat, signed)
        return {a: mat[0][0]+mat[1][1] for a, mat in cells.items()}

    for v in words:
        values = product_check(v)
        assert set(values) == set(subsets)
        assert all(values[a] == numerator[a][v] for a in subsets)
    for a in subsets:
        xsum = sum(hidden[x]*prod(x[i] for i in a) for x in words)
        assert observed(lambda v: posterior[a][v]) == Q(xsum, sum(hidden.values()))

    projections = {}
    height = Q(1, 2)
    for i in positions:
        keys = set(window(v, i) for v in words)
        by_window = {b: [v for v in words if window(v, i) == b] for b in keys}
        table = {b: Q(sum(numerator[i,][v] for v in vs), sum(den[v] for v in vs))
                 for b, vs in by_window.items()}
        projections[i] = {v: table[window(v, i)] for v in words}
        a = posterior[i,]
        f = projections[i]
        assert observed(lambda v: a[v]**2) == (
            observed(lambda v: f[v]**2) + observed(lambda v: (a[v]-f[v])**2))
        assert 0 < observed(lambda v: f[v]**4) < observed(lambda v: a[v]**4) < 1
        assert 0 < observed(lambda v: max(abs(f[v])-height, 0)**2) <= (
            observed(lambda v: max(abs(a[v])-height, 0)**2))
    g = {i: {v: max(-height, min(height, projections[i][v])) for v in words}
         for i in positions}
    # Evaluate each conditional mean with its own three independent noise
    # bits, without using the full joint table of observations.
    pushed = {}
    for i in positions:
        used = {window(v, i): g[i][v] for v in words}
        pushed[i] = {x: sum(value*3**sum(u == y for u, y in zip(window(x, i), bit))
                            for bit, value in used.items())/4**3 for x in words}
    errors = {}
    for i in (2, 4):
        same = observed(lambda v: g[0][v]*g[i][v])
        split = sum(hidden[x]*pushed[0][x]*pushed[i][x] for x in words)/sum(hidden.values())
        errors[i] = same - split
        a, b, ab = posterior[0,], posterior[i,], posterior[0, i]
        defect = observed(lambda v: abs(ab[v]-a[v]*b[v]))
        assert defect > 0
        if i == 4:
            assert errors[i] == 0
            xpair = observed(lambda v: ab[v])
            errors_of_factors = observed(lambda v: abs(a[v]-g[0][v])+abs(b[v]-g[i][v]))
            assert 0 < abs(xpair-split) <= defect + errors_of_factors
        else:
            assert errors[i] != 0
    return len(words)**2, len(words)*len(subsets), errors[2]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the checks are active.")
    print("width tests, both arguments off grid, increasing forward secants:", *widths())
    print("rational resolvent interpolations:", interpolation())
    states, coefficients, overlap = local_projections()
    print("joint states and marked coefficients:", states, coefficients)
    print("disjoint error 0, overlap error", overlap)
