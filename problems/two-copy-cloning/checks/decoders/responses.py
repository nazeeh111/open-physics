"""State construction and exact response bounds on a 22-entry support.

A string like "01 01 10" gives the two referee bits followed by Alice's
bit and slot and Bob's bit and slot. Overall scaling is immaterial.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def endpoint(r, s, z, bob=False):
    if bob:
        r, s = s, r
    g = r ^ s ^ z
    return g, 2*(g ^ r)+(g ^ s)


def label(bit, k, y=False):
    slot = k ^ bit if k < 2 else k
    if y and slot < 3:
        slot = (slot - 1) % 3
    return bit, slot


def build_state(v):
    """Twice the sum of the six accepted columns with coefficients v."""
    out = defaultdict(Q)
    for r, s in product(range(2), repeat=2):
        for z in range(2):
            out[r, s, endpoint(r, s, z), (z, 0)] += v["L"]
            out[r, s, (z, 0), endpoint(r, s, z, True)] += v["R"]
        for k in range(3):
            end = "01" if k < 2 else "2"
            out[r, s, label(r, k), label(s, k)] += v["X"+end]
            out[r, s, label(s, k, True), label(r, k, True)] += v["Y"+end]
    check(len(out) == 22, "unexpected support")
    return dict(out)


def paired(t):
    check(0 < t < 1, "use a parameter strictly between zero and one")
    gamma = (2/t-1-t)/4
    return build_state(dict(L=gamma, R=gamma, X01=1, X2=t, Y01=1, Y2=t))


def key(entry):
    r, s, (g, k), (h, j) = entry
    return f"{r}{s} {g}{k} {h}{j}"


def export(state):
    return {key(k): str(state[k]) for k in sorted(state)}


def read(entries, number):
    template = paired(Q(1, 3))
    check(type(entries) is dict and set(entries) == set(map(key, template)),
          "provide all 22 entries in the template, with no additional keys")
    data = {k: number(entries[key(k)]) for k in template}
    check(min(data.values()) > 0, "all 22 amplitudes must be positive")
    return data


def swapped(state):
    def permute(a):
        return a[0], (0, 2, 1, 3)[a[1]]
    return {(s, r, permute(a), permute(b)): w for (r, s, a, b), w in state.items()}


def split(block):
    """Try every balanced nonnegative split via one interval intersection."""
    u, b, a, v = block
    g = (u + b + a + v)/4
    # F = (z, g-z, u+a-g-z, 2g-u-a+z). Intersect 0 <= F <= W.
    lo = max(Q(0), g-b, u-g, u+a-2*g)
    hi = min(u, g, u+a-g, u+a+v-2*g)
    if lo <= hi:
        z = (lo + hi)/2
        f = z, g-z, u+a-g-z, 2*g-u-a+z
    else:
        f = tuple(x/2 for x in block)
    other = tuple(x-y for x, y in zip(block, f))
    check(min(f) >= 0 and min(other) >= 0, "split escaped its interval")
    return f, other


def mixed(state):
    """Canonical numerator and no-signalling upper, before division by 4H."""
    correct, wrong = [defaultdict(Q), defaultdict(Q)], [defaultdict(Q), defaultdict(Q)]
    lower = Q(0)
    for k in range(3):
        block = [state[r, s, label(r, k), label(s, k)]
                 for r, s in product(range(2), repeat=2)]
        first, second = split(block)
        lower += sum(block)**2
        for r, s in product(range(2), repeat=2):
            # Group first by r and second by s. Charge the opposite channel.
            correct[1][label(s, k)] += first[2*r+s] * sum(first[2*r:2*r+2])
            correct[0][label(r, k)] += second[2*r+s] * sum(second[s::2])
    for (r, s, a, b), x in state.items():
        if r == a[0]:
            check(s == b[0], "parity")
            continue
        if a[1] in (2, 3):
            wrong[1][b] += x*x
        elif b[1] in (2, 3):
            wrong[0][a] += x*x
        else:
            check(a[1] == b[1] == 1, "wrong pair")
            wrong[0][a] += (x/2)**2
            wrong[1][b] += (x/2)**2
    upper = 4 * sum(max(t[k], u[k]) for t, u in zip(correct, wrong)
                    for k in product(range(2), range(4)))
    check(upper >= lower, "invalid mixed prices")
    return lower, upper


def single(state, bob):
    """Canonical endpoint numerator, sharp price test, and instance data."""
    cells = defaultdict(dict)
    for (r, s, a, b), x in state.items():
        if bob:
            a, b = b, a
        check(a not in cells[b], "repeated input in one column")
        cells[b][a] = x
    prices, central = {}, {}
    for j in range(2):
        items = cells[j, 0]
        central[j, 0] = sum(items.values())
        for a, x in items.items():
            check(a not in prices, "overlapping central columns")
            prices[a] = x * central[j, 0]
    ratios = {b: sum(x*x/prices[a] for a, x in col.items()) for b, col in cells.items()}
    lower = sum(prices.values())
    check(len(prices) == 8 and max(ratios.values()) >= 1, "endpoint price check")
    return lower, lower * max(ratios.values()), cells, central


def endpoint_interval(cells, central, places=14):
    """Fit a distribution and certify lower and upper bounds.

    Decimal arithmetic proposes a point. The final checks use only
    fractions and integer square roots. Even an early exit gives bounds.
    """
    from decimal import Decimal as D, localcontext
    from math import isqrt
    keys = sorted(cells)
    a = [[cells[b].get(i, Q(0))**2 for b in keys] for i in keys]
    with localcontext() as context:
        context.prec = places + 25

        def to_d(x):
            return D(x.numerator) / D(x.denominator)

        arr = [[to_d(x) for x in row] for row in a]
        p = [to_d(central.get(i, Q(0))**2) for i in keys]
        p = [x/sum(p) for x in p]
        for _ in range(160):
            y = [sum(x*v for x, v in zip(row, p)) for row in arr]
            if min(y) <= 0:
                break
            rt = [v.sqrt() for v in y]
            grad = [sum(t/r for t, r in zip(col, rt)) for col in zip(*arr)]
            j = max(range(8), key=grad.__getitem__)
            k = min((i for i in range(8) if p[i]), key=grad.__getitem__)
            if j == k or max(grad) - sum(rt) <= sum(rt) * D(10)**(-places-3):
                break
            direction = [row[j]-row[k] for row in arr]
            lo, hi = D(0), p[k]
            for _ in range(4 * context.prec):
                step = (lo + hi)/2
                u = [x + step*dx for x, dx in zip(y, direction)]
                if min(u) <= 0 or sum(dx/x.sqrt() for x, dx in zip(u, direction)) <= 0:
                    hi = step
                else:
                    lo = step
            if not lo:
                break
            p[j] += lo
            p[k] -= lo
    p = [Q(x) for x in p]
    p = [v/sum(p) for v in p]
    check(min(p) >= 0 and sum(p) == 1, "invalid distribution")
    v = [sum(x*t for x, t in zip(row, p)) for row in a]
    if min(v) <= 0:
        # A rounded boundary step can remove a very small coordinate.
        v = [sum(row)/8 for row in a]
    unit = 10**(places + 8) * (1 + isqrt(min(v).denominator // min(v).numerator))

    def floor_root(z):
        return Q(isqrt((z.numerator * unit**2) // z.denominator), unit)

    low = sum(floor_root(x) for x in v)**2
    d = [floor_root(x) + Q(1, unit) for x in v]
    high = sum(d) * max(sum(x/y for x, y in zip(col, d)) for col in zip(*a))
    return low, high


def assess(state, places=14):
    check(set(state) == set(paired(Q(1, 3))) and min(state.values()) > 0,
          "need the 22 positive entries")
    denom = 4*sum(x*x for x in state.values())
    out = {}
    for q, z in [("00", state), ("01", state), ("10", swapped(state)), ("11", state)]:
        if q in ("01", "10"):
            value, bound = mixed(z)
            low = value
            status = "optimal" if value == bound else "undecided"
        else:
            value, bound, columns, central = single(z, q == "11")
            status = "optimal" if value == bound else "improvable"
            low = value
            if bound > value:
                lower, upper = endpoint_interval(columns, central, places)
                low, bound = max(low, lower), min(bound, upper)
        check(value <= low <= bound and low <= denom, "invalid enclosure")
        out[q] = (value/denom, low/denom, min(Q(1), bound/denom), status)
    return out
