"""Check an input by coherent forward evolution, keeping environments until the Bell tests."""

from exact import (
    ZERO,
    add,
    array,
    bar,
    compare,
    decimal_interval,
    integer,
    mul,
    product,
    put,
    relation,
    require,
    scale,
    sign,
    threshold,
    times,
)


def real(z):
    if type(z) is int:
        return (z, 0, 0)
    return tuple(integer(c) for c in array(z, 3))


def decode(rays, game):
    """The state is the sum of the indicated rank-one operators, divided by its trace."""
    a, b = game[:2]
    result = []
    for rows in array(rays):
        v = {}
        for row in array(rows):
            r, i, j, re, im = array(row, 5)
            require(
                0 <= integer(r) < 4 and 0 <= integer(i) < a and 0 <= integer(j) < b,
                "state index outside R, Alice or Bob",
            )
            require((r, i, j) not in v, "duplicate state index in one vector")
            v[r, i, j] = real(re), real(im)
        result.append(v)
    return result


def mass(v):
    total = ZERO
    for x, y in v.values():
        total = add(total, add(product(x, x), product(y, y)))
    return total


def accumulate(row, key, z, amp):
    """Add z times a cubic complex amplitude to one coherent sum."""
    u, v = row.get(key, (ZERO, ZERO))
    x, y = amp
    c, d = z
    row[key] = (add(u, add(mul(c, x), mul(-d, y))), add(v, add(mul(d, x), mul(c, y))))


def outputs(x, alice, bob, i, j):
    for (k, p), z in alice[i].items():
        for (l, q), w in bob[j].items():
            first, other1 = (q, p) if x >= 2 else (p, q)
            second, other2 = (q, p) if x % 2 else (p, q)
            yield 2 * (first // 2) + second % 2, (k, l, other1 // 2, other2 % 2), times(z, w)


def contract(game, vectors):
    """Return the expectation numerator for the scaled game and the trace of the input."""
    total = norm = ZERO
    for v in vectors:
        norm = add(norm, mass(v))
        for x, (weight, alice, bob) in enumerate(game[3]):
            sums = {}
            for (r, i, j), amp in v.items():
                for out, key, z in outputs(x, alice, bob, i, j):
                    if r == out:
                        accumulate(sums, key, z, amp)
            total = add(total, mul(weight, mass(sums)))
    require(sign(norm) > 0, "zero input state")
    return total, norm


def score(game, rays, target, digits):
    num, norm = contract(game, decode(rays, game))
    cut = threshold(target, game[2])
    cmp = compare(num, norm, cut)
    box = decimal_interval(lambda n, d: compare(num, norm, ((16 * game[2] * n, 0, 0), d)), digits)
    return {
        "numerator": list(num),
        "denominator": list(mul(16 * game[2], norm)),
        "threshold": target,
        "relation": relation(cmp),
        "digits": digits,
        "interval": list(box),
    }


def gram(game):
    """Rebuild the Hermitian matrix as a direct sum of squared Bell contractions."""
    a, b, _, rounds = game
    rows = [{} for _ in range(4 * a * b)]
    for x, (weight, alice, bob) in enumerate(rounds):
        env = {}
        for i in range(a):
            for j in range(b):
                for r, key, z in outputs(x, alice, bob, i, j):
                    put(env.setdefault(key, {}), (r * a + i) * b + j, z)
        for row in env.values():
            for i, z in row.items():
                for j, w in row.items():
                    put(rows[i], j, scale(weight, times(bar(z), w)))
    return rows
