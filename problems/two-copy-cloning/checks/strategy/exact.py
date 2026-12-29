"""Exact input format and arithmetic shared by the two Bell-test calculations."""

import json
import re
import sys
from fractions import Fraction
from math import lcm


def require(test, reason):
    if not test:
        raise ValueError(reason)


def unique(pairs):
    record = {}
    for k, v in pairs:
        require(k not in record, f"duplicate JSON key {k!r}")
        record[k] = v
    return record


def read(path):
    if path == "-":
        return json.load(sys.stdin, object_pairs_hook=unique)
    with open(path, encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=unique)


def keys(obj, needed, optional=()):
    require(type(obj) is dict, "expected a JSON object")
    missing = set(needed) - obj.keys()
    extra = obj.keys() - set(needed) - set(optional)
    require(
        not missing and not extra,
        f"missing keys {sorted(missing)}, unexpected keys {sorted(extra)}",
    )


def array(a, n=None):
    require(
        type(a) is list and (len(a) == n if n is not None else len(a) > 0),
        f"expected a list of length {n}" if n is not None else "expected a nonempty list",
    )
    return a


def integer(k):
    require(type(k) is int, "use exact integers, without decimals or exponents")
    return k


# Sparse Gaussian integer vectors. A missing entry is exactly zero.
Z, I = (0, 0), (1, 0)


def bar(z):
    return z[0], -z[1]


def times(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def scale(k, z):
    return k * z[0], k * z[1]


def put(row, key, z):
    a, b = row.get(key, Z)
    value = a + z[0], b + z[1]
    if value == Z:
        row.pop(key, None)
    else:
        row[key] = value


def cell(z):
    if type(z) is int:
        return z, 0
    a, b = array(z, 2)
    return integer(a), integer(b)


def channel(obj):
    """Return the positive squared denominator and columns indexed by (environment, output)."""
    if type(obj) is dict and "route" in obj:
        keys(obj, ["route"])
        route = [integer(k) for k in array(obj["route"])]
        require(
            min(route) >= 0 and len(route) == len(set(route)),
            "route must have distinct nonnegative entries",
        )
        return 1, [{divmod(k, 4): I} for k in route]
    keys(obj, ["scale", "kraus"])
    d = integer(obj["scale"])
    require(d > 0, "scale must be positive")
    ks = array(obj["kraus"])
    n = len(array(array(ks[0], 4)[0]))
    columns = [{} for _ in range(n)]
    for env, k in enumerate(ks):
        for out, row in enumerate(array(k, 4)):
            for i, z in enumerate(array(row, n)):
                if (value := cell(z)) != Z:
                    columns[i][env, out] = value
    for i, u in enumerate(columns):
        for j in range(i + 1):
            v = columns[j]
            terms = [times(bar(z), v[key]) for key, z in u.items() if key in v]
            inner = tuple(map(sum, zip(*terms))) if terms else Z
            require(
                inner == (d * (i == j), 0), f"trace preservation fails at input columns {i}, {j}"
            )
    return d, columns


def player(part, unused, name):
    names = ["00", "01", "10", "11"]
    keys(part, [q for q in names if q != unused], [unused])
    gates = []
    n = None
    for q in names:
        if q not in part:
            gates.append(None)
            continue
        try:
            d, cols = channel(part[q])
            require(n is None or n == len(cols), "inconsistent input dimensions")
        except ValueError as exc:
            raise ValueError(f"{name} {q} — {exc}") from exc
        n = len(cols)
        gates.append((d, cols))
    # A discarded input can be recorded in the environment with output 00.
    gates[names.index(unused)] = 1, [{(i, 0): I} for i in range(n)]
    return n, gates


def parse(obj):
    keys(obj, ["alice", "bob"])
    a, alice = player(obj["alice"], "11", "Alice")
    b, bob = player(obj["bob"], "00", "Bob")
    den = lcm(*(u[0] * v[0] for u, v in zip(alice, bob)))
    rounds = [(den // (d * e), x, y) for (d, x), (e, y) in zip(alice, bob)]
    return a, b, den, rounds


# Elements of Z[tau]. The largest root of T^3 - 14 T^2 + 47 T - 26
# lies in (9,10). The polynomial has no root mod 3 and is irreducible.
ZERO, ONE, TAU = (0, 0, 0), (1, 0, 0), (0, 1, 0)


def add(u, v):
    return u[0] + v[0], u[1] + v[1], u[2] + v[2]


def mul(k, u):
    return k * u[0], k * u[1], k * u[2]


def product(u, v):
    a, b, c = u
    x, y, z = v
    h = c * z
    k = b * z + c * y + 14 * h
    return (
        a * x + 26 * k,
        a * y + b * x + 26 * h - 47 * k,
        a * z + b * y + c * x - 47 * h + 14 * k,
    )


def sign(u):
    a, b, c = u
    if not (b or c):
        return (a > 0) - (a < 0)
    lo, hi, d = 9, 10, 1
    while True:
        if a * d * d + min(b * lo, b * hi) * d + min(c * lo * lo, c * hi * hi) > 0:
            return 1
        if a * d * d + max(b * lo, b * hi) * d + max(c * lo * lo, c * hi * hi) < 0:
            return -1
        m, d = lo + hi, d * 2
        if ((m - 14 * d) * m + 47 * d * d) * m < 26 * d**3:
            lo, hi = m, hi * 2
        else:
            lo, hi = lo * 2, m


def threshold(text, den):
    """Represent 16 * den * target probability as a cubic integer divided by a positive integer."""
    if text == "cubic":
        return mul(den, TAU), 1
    require(
        type(text) is str and re.fullmatch(r"[0-9]+(?:\.[0-9]+|/[0-9]+)?", text),
        "choose cubic, a decimal or a fraction in [0,1]",
    )
    try:
        q = Fraction(text)
    except ZeroDivisionError as exc:
        raise ValueError("threshold has zero denominator") from exc
    require(0 <= q <= 1, "threshold is outside [0,1]")
    v = 16 * den * q
    return (v.numerator, 0, 0), v.denominator


def compare(num, norm, cut):
    """Compare num / norm against the scaled threshold."""
    u, d = cut
    return sign(add(mul(d, num), mul(-1, product(u, norm))))


def decimal_interval(test, places):
    """test(a,b) compares the probability with a/b. Return integers in units of 10^-places."""
    require(1 <= integer(places) <= 100, "digits must be in [1,100]")
    lo, hi = 0, 10**places
    base = hi
    while hi - lo > 1:
        m = (lo + hi) // 2
        c = test(m, base)
        if c == 0:
            return m, m
        if c > 0:
            lo = m
        else:
            hi = m
    if test(lo, base) == 0:
        return lo, lo
    if test(hi, base) == 0:
        return hi, hi
    return lo, hi


def show(box, digits):
    def f(v):
        a, b = divmod(v, 10**digits)
        return f"{a}.{b:0{digits}d}"

    lo, hi = map(f, box)
    return f"= {lo}" if lo == hi else f"in ({lo}, {hi})"


def relation(c):
    return {-1: "below", 0: "equal", 1: "above"}[c]


def components(rows):
    """Keep global input indices so the computed state can be played without a relabeling."""
    todo = set(range(len(rows)))
    while todo:
        seen = set()
        pending = [min(todo)]
        while pending:
            i = pending.pop()
            if i in seen:
                continue
            seen.add(i)
            for j, z in rows[i].items():
                require(rows[j].get(i) == bar(z), "non-Hermitian effect")
                if j not in seen:
                    pending.append(j)
        todo.difference_update(seen)
        yield sorted(seen)
