"""Independent arithmetic for the audit. Exponents use six signed digits."""

from math import gcd

from physical import require

RADIX = 4096
POWERS = [RADIX**j for j in range(6)]
HALF = RADIX // 2
OFFSET = HALF * sum(POWERS)


def code(e):
    require(len(e) == 6 and max(map(abs, e)) < 64, "degree bound")
    return sum(j * p for j, p in zip(e, POWERS))


def digits(n):
    h = n + OFFSET
    v = tuple((h // p) % RADIX - HALF for p in POWERS)
    require(code(v) == n, "exponent packing")
    return v


def convert(p):
    return {code(k): v for k, v in p.items()}


def push(v, w, d=1, e=0):
    for i, x in w.items():
        z = v.get(i + e, 0) + d * x
        if z:
            v[i + e] = z
        else:
            v.pop(i + e, None)


def multiply(*args):
    t = {0: 1}
    for v in args:
        z = {}
        for a, b in v.items():
            push(z, t, b, a)
        t = z
    for k in t:
        digits(k)
    return t


def scale(q, s):
    return {i: a * s for i, a in q.items() if s * a}


def reduce_row(row):
    # Primitive integer coefficients, smallest power in each coordinate
    # removed. Thus a row and any nonzero signed monomial multiple agree.
    if not row:
        return ()
    allkeys = {k for p in row.values() for k in p}
    lo = code(tuple(map(min, zip(*(digits(i) for i in allkeys)))))
    g = gcd(*(n for p in row.values() for n in p.values()))
    values = tuple(
        (a, tuple(sorted((digits(k - lo), n // g) for k, n in row[a].items())))
        for a in sorted(row)
        if row[a]
    )
    if values[0][1][0][1] < 0:
        return tuple((a, tuple((e, -v) for e, v in p)) for a, p in values)
    return values


def det(a):
    # Subset expansion. At stage r the keys select occupied columns.
    n = len(a)
    dp = {0: {0: 1}}
    for row in a:
        require(len(row) == n, "square")
        nd = {}
        for m, b in dp.items():
            for j, c in enumerate(row):
                if (m >> j) & 1 or not c:
                    continue
                dest = nd.setdefault(m | (1 << j), {})
                push(dest, multiply(b, c), (-1) ** ((m >> (j + 1)).bit_count()))
        dp = nd
    return dp.get((1 << n) - 1, {})


def primitive(p):
    if not p:
        return {}
    a = reduce_row({0: p})
    return {code(k): x for k, x in a[0][1]}


def divisible(a, b):
    r = primitive(a)
    w = primitive(b)
    require(r and len(w) > 1, "division arguments")
    quotient = {}
    while r:
        i, j = max(r), max(w)
        v = digits(i - j)
        if min(v) < 0 or r[i] % w[j]:
            return {}
        t = r[i] // w[j]
        quotient[i - j] = t
        push(r, w, -t, i - j)
    require(primitive(multiply(w, quotient)) == primitive(a), "division check")
    return primitive(quotient)


def nonvanishing(p, factors):
    """Strict signs, strict triangle inequality, or division by positive factors."""
    q = primitive(p)
    if not q:
        return False
    for y in factors:
        if len(y) < 2:
            continue
        while len(q) > 1:
            t = divisible(q, y)
            if not t:
                break
            q = t
    if len(q) == 1:
        return True
    if all(not any(digits(k)[3:]) for k in q):
        return all(x > 0 for x in q.values())
    if all(not any(digits(k)[:3]) for k in q):
        return max(map(abs, q.values())) * 2 > sum(map(abs, q.values()))
    return False


def powers_of_binomial(p, b):
    if not p:
        return False
    q = primitive(p)
    count = 0
    while q and len(q) > 1:
        q = divisible(q, b)
        count += 1
    return count > 0 and len(q) == 1
