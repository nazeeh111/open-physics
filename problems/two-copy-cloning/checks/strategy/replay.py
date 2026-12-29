"""Verify an optimization report by full Bell contractions and integer power sums."""

from exact import (
    ONE,
    ZERO,
    add,
    array,
    compare,
    components,
    integer,
    keys,
    product,
    relation,
    require,
    sign,
    threshold,
)
from forward import contract, decode, gram


def traces(rows):
    """Compute tr(G^j), j=1,...,n, from the norms and pairings of consecutive powers."""
    n = len(rows)
    power = [0] * (n + 1)
    for seed in range(n):
        v = {seed: (1, 0)}
        for j in range(1, n + 1, 2):
            w = {}
            for i, (u, v0) in v.items():
                for k, (a, b) in rows[i].items():
                    x, y = w.get(k, (0, 0))
                    w[k] = (x + a * u + b * v0, y + a * v0 - b * u)
            power[j] += sum(x * w[i][0] + y * w[i][1] for i, (x, y) in v.items() if i in w)
            if j < n:
                power[j + 1] += sum(a * a + b * b for a, b in w.values())
            v = {i: z for i, z in w.items() if z != (0, 0)}
            if not v:
                break
    return power


def verify_factors(rows, factors):
    n = len(rows)
    polynomial = [1]
    require(sum(len(array(p)) - 1 for p in array(factors)) == n, "wrong characteristic degree")
    for p in factors:
        require(len(p) >= 2 and integer(p[0]) == 1, "expected monic nonconstant factors")
        result = [0] * (len(polynomial) + len(p) - 1)
        for j, c in enumerate(p):
            for i, h in enumerate(polynomial):
                result[i + j] += integer(c) * h
        polynomial = result
    # Newton identities determine the monic characteristic polynomial uniquely.
    expected = [1]
    for block in components(rows):
        indices = {i: j for j, i in enumerate(block)}
        part = [{indices[j]: z for j, z in rows[i].items()} for i in block]
        power = traces(part)
        coeff = [1]
        for j in range(1, len(block) + 1):
            c, r = divmod(-sum(coeff[j - k] * power[k] for k in range(1, j + 1)), j)
            require(r == 0, "nonintegral characteristic coefficient")
            coeff.append(c)
        result = [0] * (len(expected) + len(block))
        for i, c in enumerate(expected):
            for j, h in enumerate(coeff):
                result[i + j] += c * h
        expected = result
    require(expected == polynomial, "characteristic polynomial does not match the game")


def shift(p, cut):
    """Expand d^n p((u+Y)/d) in ascending powers of Y."""
    u, d = cut
    s, e = [ONE], 1
    for c in p[1:]:
        e *= d
        t = [(c * e, 0, 0)] + s
        for j, k in enumerate(s):
            t[j] = add(t[j], product(k, u))
        s = t
    if any(sign(z) < 0 for z in s):
        return 1
    return 0 if s[0] == ZERO else -1


def verify(game, proof):
    keys(
        proof,
        [
            "dimensions",
            "scale",
            "factors",
            "threshold",
            "relation",
            "digits",
            "interval",
            "state",
        ],
    )
    a, b, den, _ = game
    require([integer(v) for v in array(proof["dimensions"], 2)] == [a, b], "wrong dimensions")
    require(integer(proof["scale"]) == 16 * den, "wrong scale")
    digits = integer(proof["digits"])
    require(1 <= digits <= 100, "digits must be in [1,100]")
    lo, hi = [integer(k) for k in array(proof["interval"], 2)]
    base = 10**digits
    require(0 <= lo <= hi <= base and hi - lo <= 1, "bad decimal enclosure")
    target = threshold(proof["threshold"], den)
    low, high = [((16 * den * k, 0, 0), base) for k in (lo, hi)]
    factors = proof["factors"]
    verify_factors(gram(game), factors)

    def check(cut):
        return max(shift(p, cut) for p in factors)

    cmp = check(target)
    require(relation(cmp) == proof["relation"], "wrong threshold comparison")
    require(check(low) == hi - lo and check(high) == lo - hi, "incorrect optimum interval")
    num, norm = contract(game, decode(proof["state"], game))
    require(compare(num, norm, target) == cmp, "state fails threshold comparison")
    require(
        compare(num, norm, low) == hi - lo and compare(num, norm, high) == lo - hi,
        "state fails interval check",
    )
