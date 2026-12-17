#!/usr/bin/env python3
"""Exact finite controls for reduced states of Wilson transfer bands.

S3 is used only to test the noncommuting gauge and seam identities.
The curl calculation uses four-point periodic Fourier grids. Neither
test is an extrapolation of a continuum mass or an entropy fit.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


G = list(permutations(range(3)))
I = G[0]


def mul(x, y):
    return tuple(x[j] for j in y)


def inv(x):
    return tuple(x.index(j) for j in range(3))


def w(x):
    if x == I:
        return 6
    return 3 if mul(x, x) == I else 2


def rotate(h, u):
    return tuple(mul(h, x) for x in u)


def forest_projection():
    # Three outgoing center links with exterior roots.  All rotations at
    # the center are integrated independently at the two outside slices.
    space = list(product(G, repeat=3))
    index = {u: i for i, u in enumerate(space)}
    roots = [u for u in space if u[0] == I]
    forest = [[index[rotate(h, u)] for h in G] for u in roots]
    assert len({i for block in forest for i in block}) == len(space)
    ext = (G[1], G[2])

    def half(x):
        raw, good = [], []
        for u in space:
            temporal = [w(mul(a, inv(b))) for a, b in zip(x, u)]
            spatial = [w(mul(mul(u[0], z), inv(b))) for z, b in zip(ext, u[1:])]
            value = prod(temporal)**2*prod(spatial)
            raw.append(value)
            good.append(value if min(temporal+spatial) >= 3 else 0)
        return raw, good

    # The averaged transposition on the last link commutes with all
    # left and right gauge rotations there and with the interior action.
    actions = [[index[u[:2]+(mul(h, u[2]),)] for u in space] for h in G if w(h) == 3]

    def apply(f):
        return [sum(f[perm[i]] for perm in actions) for i in range(len(f))]

    def pair(x, y):
        return sum(a*b for a, b in zip(x, y))

    def average(x):
        return [sum(x[i] for i in block) for block in forest]

    def totals(rows):
        return list(map(sum, zip(*rows)))

    tested = failures = 0
    for j in range(12):
        x, y = roots[(5*j+1) % 36], roots[(7*j+2) % 36]
        xs, ys = [half(rotate(h, x)) for h in G], [half(rotate(h, y)) for h in G]
        left, right = xs[0], ys[0]
        raw = sum(pair(a, b) for a, _ in xs for b, _ in ys)
        changed = sum(pair(a, apply(b)) for _, a in xs for _, b in ys)
        den = pair(average(left[0]), average(right[0]))
        num = pair(average(left[1]), average(apply(right[1])))
        assert raw == len(G)*den
        assert changed == len(G)*num
        assert Q(num, den)*raw == changed
        # A single common endpoint rotation does not equal the two
        # independent rotations.  This negative control is deliberate.
        if Q(num, den) != Q(pair(left[1], apply(right[1])),
                            pair(left[0], right[0])):
            failures += 1
        xsum, ysum = totals([a for _, a in xs]), totals([b for _, b in ys])
        assert pair(xsum, apply(ysum)) == changed
        tested += 1
    assert failures > 0
    print(f"Exact S3 seam projections: {tested}, failures without separation: {failures}")


# Gaussian rationals as pairs. All matrix and Fourier calculations
# are exact, including the two signs of the temporal frequency.
def add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def times(x, y):
    return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])


def scale(q, x):
    return (q*x[0], q*x[1])


def conjugate(x):
    return (x[0], -x[1])


def minus(x, y):
    return add(x, scale(-1, y))


def norm2(x):
    return x[0]**2+x[1]**2


def curl(d, k):
    return [[minus(times(u, y), times(v, x)) for v, y in zip(d, k)]
            for u, x in zip(d, k)]


def projection(d, a):
    lam = sum(map(norm2, d))
    adj = [add(*(times(conjugate(x), y) for x, y in zip(d, col)))
           for col in zip(*a)]
    return curl(d, [scale(Q(1, lam) if lam else 0, z) for z in adj])


def electric_symbol():
    zero = (0, 0)
    differences = (zero, (-1, 1), (-2, 0), (-1, -1))
    tested = omitted = 0
    for d_sp in product(differences, repeat=3):
        s = sum(map(norm2, d_sp))
        for v in (((1, 0), zero, zero), ((3, 2), (-2, 1), (0, 1)),
                  ((-1, 2), (1, 3), (0, -2))):
            cost = 0
            mixed = [[zero]*3 for _ in range(3)]
            for omega in differences:
                d = d_sp+(omega,)
                full = curl(d, v+(zero,))
                half = [[scale(Q(1, 2), x) for x in row] for row in full]
                for i in range(3):
                    half[i][3] = v[i]
                    half[3][i] = scale(-1, v[i])
                proj = projection(d, half)
                cost += sum(Q(norm2(full[i][j]), 2)-norm2(proj[i][j])
                            for i in range(4) for j in range(i+1, 4))
                for i in range(3):
                    for j in range(3):
                        mixed[i][j] = add(mixed[i][j], proj[i][j])
            spatial = curl(d_sp, v)
            assert all(mixed[i][j] == scale(2, spatial[i][j])
                       for i, j in product(range(3), repeat=2))
            if s:
                spatial_norm = sum(norm2(spatial[i][j])
                                   for i in range(3) for j in range(i+1, 3))
                resolvent = sum(Q(1, s+norm2(t)) for t in differences)
                assert cost == Q(s+4, 4)*spatial_norm*resolvent
                tested += 1
            else:
                # The full 4D harmonic mode is present in a finite-grid
                # test. It is a null set in the infinite Fourier integral.
                assert cost == sum(map(norm2, v)) and cost > 0
                omitted += 1
    print(f"Curl and reflection identities: {tested}, zero-mode controls: {omitted}")


def det(a):
    aa = [list(map(Q, row)) for row in a]
    value = Q(1)
    for i in range(len(aa)):
        j = next((j for j in range(i, len(aa)) if aa[j][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            aa[i], aa[j] = aa[j], aa[i]
            value = -value
        value *= aa[i][i]
        row = [z/aa[i][i] for z in aa[i]]
        for j in range(i+1, len(aa)):
            aa[j] = [x-aa[j][i]*y for x, y in zip(aa[j], row)]
    return value


def cycles():
    tests = 0
    for t in range(1, 17):
        for a in (Q(1), Q(5, 4), Q(2), Q(17, 3)):
            c = a*a/4
            cycle = [[0]*t for _ in range(t)]
            matrix = [[0]*t for _ in range(t)]
            for i in range(t):
                j = (i+1) % t
                for u, v in ((i, j), (j, i)):
                    cycle[u][u] += 1
                    cycle[u][v] -= 1
                    matrix[u][u] += Q(1, 4)+c
                    matrix[u][v] += Q(1, 4)-c
            assert det([row[1:] for row in cycle[1:]]) == t
            xi = (a-1)/(a+1)
            assert det(matrix) * (1-xi)**(2*t) == (1-xi**t)**2
            tests += 1
    print(f"Anchored cycles and Gaussian trace moments: {tests}")


def operator_order():
    # Isometry |0> -> q|0,0> + s|1,2>, |1> -> q|0,1> + s|1,0>.
    # In the Choi matrix only one off-diagonal pair survives the partial
    # trace. An additive positive upper replacement is sufficient. A
    # small scalar inflation of the vacuum marginal alone fails.
    def positive(a):
        for mask in range(1, 16):
            choice = [i for i in range(4) if (mask >> i) & 1]
            if det([[a[i][j] for j in choice] for i in choice]) < 0:
                return False
        return True

    tested = 0
    for n in range(6, 40):
        q, s = Q(n*n-1, n*n+1), Q(2*n, n*n+1)
        assert q*q+s*s == 1
        rho = [q*q, q*q, s*s, s*s]
        state = [[rho[i] if i == j else 0 for j in range(4)] for i in range(4)]
        state[0][3] = state[3][0] = q*s
        upper = [[(rho[i]+q*s if i == j else 0)-state[i][j]
                  for j in range(4)] for i in range(4)]
        scaled = [[((1+2*q*s)*rho[i] if i == j else 0)-state[i][j]
                   for j in range(4)] for i in range(4)]
        assert positive(state) and positive(upper) and not positive(scaled)
        # A kernel vector with full-rank reduction forbids every
        # nonzero positive common lower density times identity.
        null = [s, 0, 0, -q]
        assert all(sum(x*y for x, y in zip(row, null)) == 0 for row in state)
        assert s*q > 0 and state[:2] == [[q*q, 0, 0, q*s], [0, q*q, 0, 0]]
        twice = [[(2*rho[i] if i == j else 0)-state[i][j]
                  for j in range(4)] for i in range(4)]
        assert positive(twice) and det(twice) == 0
        tested += 1
    print(f"Reference-system upper bounds and failed scalar replacements: {tested}")


def finite_shear():
    # A discrete test of the exact order of multiplication.  The chosen
    # boundary bump is noncentral and the loop map is noncommutative.
    def bump(x):
        return 1+G.index(x)

    def rho(x):
        return sum(bump(mul(x, u))*bump(u) for u in G)

    def path(g):
        return mul(g, G[2])

    def moved(a, g):
        return mul(path(g), a)

    tested = wrong = 0
    for ap, a, gp, g in product(G, repeat=4):
        direct = sum(bump(mul(moved(ap, gp), inv(b)))*bump(mul(moved(a, g), inv(b)))
                     for b in G)
        relative = mul(ap, inv(a))
        sheared = rho(mul(mul(path(gp), relative), inv(path(g))))
        bad = rho(mul(mul(relative, path(gp)), inv(path(g))))
        assert direct == sheared
        wrong += int(direct != bad)
        tested += 1
    assert wrong > 0
    print(f"Nonabelian shear checks: {tested}, wrong-order failures: {wrong}")


def retained():
    # Distinct and tied geometric weights. Compare every threshold
    # and every diagonal in the finite half-integral rank polytope.
    tested = 0
    for a, b in ((Q(1, 3), Q(1, 2)), (Q(1, 3), Q(1, 3)), (Q(1, 4), Q(1, 2))):
        weights = sorted((a**i*b**j for i in range(3) for j in range(2)), reverse=True)
        c = sum(weights)
        weights = [w/c for w in weights]
        for d in product((0, Q(1, 2), 1), repeat=len(weights)):
            rank = Q(sum(d))
            if rank.denominator != 1:
                continue
            fixed = sum(x*y for x, y in zip(d, weights))
            assert fixed <= sum(weights[:int(rank)])
            tested += 1
        for threshold in set(weights):
            indices = [i for i, x in enumerate(weights) if x >= threshold]
            assert sum(weights[i]/(7*weights[i]) for i in indices) == Q(len(indices), 7)
    print(f"Retained fractions on tied and untied spectra: {tested}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to keep the assertions.")
    forest_projection()
    electric_symbol()
    cycles()
    operator_order()
    finite_shear()
    retained()
