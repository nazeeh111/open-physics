"""Build the effect from local matrix elements, then compute its characteristic polynomial."""

from math import gcd

from exact import (
    ONE,
    ZERO,
    I,
    Z,
    add,
    bar,
    compare,
    components,
    decimal_interval,
    product,
    put,
    relation,
    require,
    scale,
    sign,
    threshold,
    times,
)
from forward import accumulate, contract


def local(columns, mask):
    """Pull each addressed matrix unit back through one channel."""
    table = {}
    for i, col in enumerate(columns):
        for (env, u), z in col.items():
            table.setdefault((env, u & (3 - mask)), []).append((i, u & mask, z))
    mat = [{} for _ in range(16)]
    for v in table.values():
        for i, r, z in v:
            for j, t, w in v:
                put(mat[4 * r + t], (i, j), times(bar(z), w))
    return [mat[4 * (r & mask) + (t & mask)] for r in range(4) for t in range(4)]


def effect(game):
    """Matrix G = 16 * den * effect, built without the two players' joint output."""
    a, b, _, rounds = game
    rows = [{} for _ in range(4 * a * b)]
    for x, (weight, alice, bob) in enumerate(rounds):
        for k, (u, v) in enumerate(zip(local(alice, 3 - x), local(bob, x))):
            r, t = divmod(k, 4)
            for (i, j), z in u.items():
                for (l, m), w in v.items():
                    put(
                        rows[(r * a + i) * b + l], (t * a + j) * b + m, scale(weight, times(z, w))
                    )
    return rows


def leading(rows, block):
    """Characteristic polynomials of nonempty leading submatrices in this component.

    Add one border (v, a) to B. Expand the scalar Schur complement
    z - a - v* (zI-B)^(-1) v at infinity and retain the polynomial part
    after multiplying by det(zI-B). No division or numerical pivoting.
    """
    p = [1]
    for k, i in enumerate(block):
        row = rows[i]
        moments = [row.get(i, Z)[0]]
        v = {j: bar(z) for j, z in row.items() if j < i}
        w = v
        for h in range(k):
            m = sum(x * w[j][0] + y * w[j][1] for j, (x, y) in v.items() if j in w)
            moments.append(m)
            if h + 1 < k:
                tmp = {}
                for j, t in w.items():
                    for l, z in rows[j].items():
                        if l < i:
                            put(tmp, l, times(bar(z), t))
                w = tmp
        q = p + [0]
        for j, m in enumerate(moments):
            if m:
                for l in range(k - j + 1):
                    q[l + j + 1] -= m * p[l]
        p = q
        yield p


def polynomial(rows, block):
    return next(p for p in leading(rows, block) if len(p) == len(block) + 1)


def largest(coeff, cut):
    """Compare the largest root with cut. All roots must be real."""
    u, d = cut
    p = coeff
    meet = False
    while len(p) > 1:
        if u[1:] == (0, 0):
            value, e = p[0], 1
            for c in p[1:]:
                e *= d
                value = u[0] * value + c * e
            s = (value > 0) - (value < 0)
        else:
            value, e = (p[0], 0, 0), 1
            for c in p[1:]:
                e *= d
                value = add(product(u, value), (c * e, 0, 0))
            s = sign(value)
        if s < 0:
            return 1
        meet |= s == 0
        # Signs of successive derivatives give the signs of the shifted coefficients.
        p = [(len(p) - 1 - i) * c for i, c in enumerate(p[:-1])]
    return 0 if meet else -1


def maximum(factors, cut):
    result = -1
    for p in factors:
        result = max(result, largest(p, cut))
        if result > 0:
            break
    return result


def ray(rows, p, v, root, game):
    """Evaluate the divided difference (p(G)-p(root))/(G-root) on v, clearing denominators."""
    u, d = root
    h, e = ONE, 1
    w = {i: ((z[0], 0, 0), (z[1], 0, 0)) for i, z in v.items()}
    for c in p[1:-1]:
        e *= d
        h = add(product(u, h), (c * e, 0, 0))
        r = {}
        for j, amp in w.items():
            for i, z in rows[j].items():
                accumulate(r, i, scale(d, bar(z)), amp)
        for i, z in v.items():
            accumulate(r, i, z, (h, ZERO))
        w = {i: z for i, z in r.items() if z != (ZERO, ZERO)}
    a, b = game[:2]
    common = 0
    for x, y in w.values():
        common = gcd(common, *x, *y)
    require(common, "zero candidate state")

    def reduce(z):
        return tuple(t // common for t in z)

    return {(i // (a * b), i // b % a, i % b): (reduce(x), reduce(y)) for i, (x, y) in w.items()}


def witness(game, rows, blocks, factors, cut, strict):
    """Interlacing isolates one simple eigenvalue. Lift an input and check it on the channels."""
    block = next(b for b, f in zip(blocks, factors) if largest(f, cut) >= int(strict))
    for k, p in enumerate(leading(rows, block)):
        if largest(p, cut) >= int(strict):
            break
    # Removing the last coordinate loses the winning eigenvalue. Its
    # eigenvector therefore has nonzero last coordinate.
    ids = set(block[: k + 1])
    part = {i: {j: z for j, z in rows[i].items() if j in ids} for i in ids}
    v = {block[k]: I}
    lo, hi, d = 0, 16 * game[2], 1
    while True:
        root = ((hi, 0, 0), d) if strict else cut
        state = ray(part, p, v, root, game)
        c = compare(*contract(game, [state]), cut)
        if c == int(strict):

            def short(z):
                return list(z) if z[1:] != (0, 0) else z[0]

            return [
                [[r, i, k, short(x), short(y)] for (r, i, k), (x, y) in sorted(state.items())]
            ]
        require(strict, "forward check failed on equality state")
        for _ in range(8):
            m, d = lo + hi, d * 2
            if largest(p, ((m, 0, 0), d)) > 0:
                lo, hi = m, 2 * hi
            else:
                lo, hi = 2 * lo, m


def solve(game, target, digits):
    den = game[2]
    cut = threshold(target, den)
    rows = effect(game)
    blocks = list(components(rows))
    factors = [polynomial(rows, block) for block in blocks]
    distinct = list(dict.fromkeys(map(tuple, factors)))
    cmp = maximum(distinct, cut)

    def scaled(m, d):
        g = gcd(16 * den * m, d)
        return ((16 * den * m // g, 0, 0), d // g)

    box = decimal_interval(lambda m, d: maximum(distinct, scaled(m, d)), digits)
    floor = scaled(box[0], 10**digits)
    if cmp == 0 or (cmp > 0 and compare(floor[0], (floor[1], 0, 0), cut) <= 0):
        ray_cut, strict = cut, cmp > 0
    else:
        ray_cut, strict = floor, box[0] != box[1]
    rays = witness(game, rows, blocks, factors, ray_cut, strict)
    return {
        "dimensions": list(game[:2]),
        "scale": 16 * den,
        "factors": factors,
        "threshold": target,
        "relation": relation(cmp),
        "digits": digits,
        "interval": list(box),
        "state": rays,
    }
