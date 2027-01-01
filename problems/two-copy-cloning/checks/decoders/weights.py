"""Small exact calculations for the two weighted cloning strategies.

A row is a physical accepted vector. Nonorthogonal coordinates within one
question are handled by that question's own Gram matrix. The order exposed
to users is 00, 01, 10, 11. All calculations, including interval checks,
use rational arithmetic. No files are written.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm

ORDER = ("00", "01", "10", "11")
FAMILIES = ("cycle", "reuse")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def number(s, limit=100):
    """An integer, a fraction or an exact decimal with a bounded representation."""
    check(type(s) in (str, int) and len(str(s)) <= limit,
          f"expected a rational number of up to {limit} characters")
    s = str(s)
    check(not set(s).difference("0123456789.+-/"), "use integers, decimals or fractions")
    return Q(s)


def normalize(values):
    p = [number(v) for v in values]
    check(len(p) == 4 and min(p) >= 0 and sum(p) > 0,
          "give four nonnegative weights in order 00 01 10 11, with positive sum")
    return [x / sum(p) for x in p]


def gram(name, d):
    """Return (question number, label) pairs and the rational Gram matrix."""
    check(type(d) is int and d >= 2, "the local dimension must be an integer at least 2")
    if name == "cycle":
        check(d == 2, "the cycle calculation is for qubits")
        # Endpoints use two equal addresses, the strong columns two equal slots.
        # No column is divided by sqrt(2).
        labels = [(0, "L"), (3, "R"), (1, "X01"), (1, "X2"), (2, "Y01"), (2, "Y2")]
        nums = [[8, 2, 4, 0, 4, 0], [2, 8, 4, 0, 4, 0],
                [4, 4, 8, 0, 2, 2], [0, 0, 0, 4, 2, 0],
                [4, 4, 2, 2, 8, 0], [0, 0, 2, 0, 0, 4]]
        return labels, [[Q(x, 4) for x in row] for row in nums]
    check(name == "reuse", "unknown decoder family")
    # u_0,u_1 themselves form the basis. Its metric is g, not I.
    def g(i, j):
        return Q(1, 1 if i == j else d)

    def entry(x, y):
        if x[0] in (1, 2):
            if y[0] in (1, 2):
                return g(x[0], y[0]) * g(x[1], y[1]) * g(x[2], y[2])
            return entry(y, x)
        if y[0] in (0, 3):
            return g(x[1], y[1]) / (1 if x[0] == y[0] else d*d)
        i, j, k = y
        if x[0] == 3:
            j, k = k, j
        return g(i - 1, j) * g(x[1], k) / d

    cols = [(i, j) for i in (0, 3) for j in range(2)]
    cols.extend(product((1, 2), range(2), range(2)))
    labels = [(v[0], "LXYR"[v[0]] + "".join(map(str, v[1:]))) for v in cols]
    return labels, [[entry(x, y) for y in cols] for x in cols]


def model(name, d, weights):
    labels, full = gram(name, d)
    keep = [i for i, (q, _) in enumerate(labels) if weights[q]]
    g = [[full[i][j] for j in keep] for i in keep]
    b = [[full[i][j] / weights[labels[i][0]] if labels[i][0] == labels[j][0] else Q(0)
          for j in keep] for i in keep]
    return labels, full, keep, g, b


def slack(g, b, value):
    return [[value*y-x for x, y in zip(row, budget)] for row, budget in zip(g, b)]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def multiply(a, x):
    return [dot(row, x) for row in a]


def negative_direction(a):
    """Eliminate a symmetric matrix, returning a direction of strict failure."""
    m = [row[:] for row in a]
    n = len(a)
    v = [Q(0)] * n
    for i, row in enumerate(m):
        if row[i] < 0:
            v[i] = Q(1)
            break
        if not row[i]:
            j = next((j for j in range(i + 1, n) if row[j]), None)
            if j is None:
                continue
            v[i] = -(abs(m[j][j]) + 1) / (2 * row[j])
            v[j] = Q(1)
            break
        for j in range(i + 1, n):
            if m[j][i]:
                c = m[j][i] / row[i]
                for k in range(i + 1, n):
                    m[j][k] -= c * row[k]
    else:
        return None
    for k in range(i - 1, -1, -1):
        if m[k][k]:
            v[k] = -dot(m[k][k+1:], v[k+1:]) / m[k][k]
    check(dot(v, multiply(a, v)) < 0, "internal direction check failed")
    return v


def psd_by_polynomial(a):
    """Independent of elimination. Test all coefficients of det(zI+A).

    Newton identities obtain the elementary symmetric polynomials from
    traces of powers. A negative eigenvalue would give a positive root.
    """
    n = len(a)
    scale = lcm(*(x.denominator for row in a for x in row))
    m = [[int(x * scale) for x in row] for row in a]
    power, traces, coeff = m, [0], [1]
    for k in range(1, n + 1):
        traces.append(sum(power[i][i] for i in range(n)))
        u = sum((-1)**(i-1)*traces[i]*coeff[k-i] for i in range(1, k+1))
        c, r = divmod(u, k)
        check(not r, "nonintegral characteristic coefficient")
        if c < 0:
            return False
        coeff.append(c)
        if k < n:
            power = [[dot(row, col) for col in m] for row in power]
    return True


def primitive(v):
    den = lcm(*(x.denominator for x in v))
    p = [int(x*den) for x in v]
    div = gcd(*p)
    check(div > 0, "zero coefficient list")
    if sum(p) < 0:
        div = -div
    return [x // div for x in p]


def question_scores(name, d, full, labels, v):
    """Four scores of the explicit state. Project onto each accepted space.

    For these columns the range compression is exact. The metrics are
    diag(2,1) on a cycle mixed pair and g or g tensor g on reuse columns.
    """
    z = multiply(full, v)
    norm = dot(v, z)
    check(norm > 0, "column sum has zero norm")
    inverse = [[Q(d*d, d*d-1), Q(-d, d*d-1)], [Q(-d, d*d-1), Q(d*d, d*d-1)]]
    scores = []
    for q in range(4):
        idx = [i for i, (k, _) in enumerate(labels) if k == q]
        if name == "cycle":
            val = sum(z[i]**2 / full[i][i] for i in idx)
        else:
            block = inverse
            if len(idx) == 4:
                block = [[inverse[i//2][j//2]*inverse[i%2][j%2]
                          for j in range(4)] for i in range(4)]
            y = [z[i] for i in idx]
            val = dot(y, multiply(block, y))
        check(0 <= val <= norm, "invalid probability")
        scores.append(val/norm)
    return scores


def enclose(name, d, weights, digits):
    labels, _, keep, g, b = model(name, d, weights)
    scale = 10**digits
    low, high = 0, scale
    witness = negative_direction(slack(g, b, Q(0)))
    while high > low + 1:
        midpoint = (low + high) // 2
        v = negative_direction(slack(g, b, Q(midpoint, scale)))
        if v is None:
            high = midpoint
        else:
            low, witness = midpoint, v
    p = [0] * len(labels)
    for i, x in zip(keep, primitive(witness)):
        p[i] = x
    return {"family": name, "lower": low, "upper": high,
            "coefficients": {label: x for (_, label), x in zip(labels, p)}}


def verify_item(item, d, weights, digits):
    check(type(item) is dict and set(item) == {"family", "lower", "upper", "coefficients"},
          "unexpected result keys")
    name = item["family"]
    labels, full, keep, g, b = model(name, d, weights)
    low, high = item["lower"], item["upper"]
    scale = 10**digits
    check(type(low) is type(high) is int and 0 <= low and low+1 == high <= scale,
          "bad interval")
    check(psd_by_polynomial(slack(g, b, Q(high, scale))), "upper endpoint fails")
    entries = item["coefficients"]
    check(type(entries) is dict and set(entries) == {k for _, k in labels},
          "missing or extra column")
    v = [entries[k] for _, k in labels]
    check(all(type(x) is int for x in v), "integer coefficients required")
    check(all(i in keep or not x for i, x in enumerate(v)), "inactive coefficients")
    y = [v[i] for i in keep]
    den = dot(y, multiply(b, y))
    check(den > 0, "bad denominator")
    quot = dot(y, multiply(g, y))/den
    scores = question_scores(name, d, full, labels, v)
    score = dot(weights, scores)
    check(Q(low, scale) < quot <= score <= Q(high, scale), "witness fails")
    return scores


def verify(data):
    check(type(data) is dict and set(data) ==
          {"format", "dimension", "digits", "weights", "results"}, "bad envelope")
    check(data["format"] == "two-copy/weighted-1", "unknown format")
    digits, d = data["digits"], data["dimension"]
    check(type(d) is int and 2 <= d <= 10**6 and type(digits) is int and 1 <= digits <= 50,
          "dimension or precision out of range")
    raw = data["weights"]
    check(type(raw) is dict and set(raw) == set(ORDER), "invalid question labels")
    p = normalize([raw[k] for k in ORDER])
    items = data["results"]
    expected = list(FAMILIES) if d == 2 else ["reuse"]
    check(type(items) is list and all(type(x) is dict for x in items) and
          [item.get("family") for item in items] == expected, "missing decoder family")
    return [verify_item(item, d, p, digits) for item in items]


def calculate(raw, d, digits):
    p = normalize(raw)
    check(2 <= d <= 10**6 and 1 <= digits <= 50, "use dimension 2..10^6 and 1..50 digits")
    items = [enclose(k, d, p, digits) for k in FAMILIES if k == "reuse" or d == 2]
    data = {"format": "two-copy/weighted-1", "dimension": d, "digits": digits,
            "weights": dict(zip(ORDER, map(str, raw))), "results": items}
    return data
