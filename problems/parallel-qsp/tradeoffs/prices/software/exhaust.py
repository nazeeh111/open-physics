"""Independent small-table audit for squared interval norms.

Only the Python standard library is needed. All decisions use integers or
fractions. The input gives the root locations and multiplicities directly.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, pairwise
from math import comb, gcd, lcm, prod

MAX_ROOTS = 24
MAX_SLOTS = 32
MAX_ROWS = 65536
MAX_STATES = 300000
MAX_EDGES = 12000000
MAX_TIES = 30000


class LimitError(ValueError):
    """A workload limit was reached before a complete result was available."""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def limit(condition, message):
    if not condition:
        raise LimitError(message)


def integer(x, least=0):
    require(type(x) is int and x >= least, "invalid integer")
    return x


def coordinate(x):
    require(type(x) in (str, int), "use an integer or a quoted rational coordinate")
    if type(x) is str:
        limit(len(x) <= 512, "coordinate text too long")
        mantissa, *rest = x.lower().split("e")
        if rest:
            require(len(rest) == 1 and mantissa, "invalid decimal")
            limit(abs(int(rest[0])) <= 256, "decimal exponent too large")
    try:
        value = Q(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid coordinate") from exc
    limit(
        max(value.numerator.bit_length(), value.denominator.bit_length()) <= 256,
        "coordinate too large",
    )
    return value


def vector(row, length):
    require(type(row) in (tuple, list) and len(row) == length, "row length")
    return tuple(integer(c) for c in row)


def parse(problem, rows, bits):
    require(
        type(problem) is dict
        and set(problem) in ({"k", "q", "sites"}, {"k", "q", "sites", "degrees"}),
        "input fields",
    )
    limit(integer(bits, 8) <= 256, "at most 256 bits")
    k, q = integer(problem["k"], 2), integer(problem["q"], 1)
    limit(k <= MAX_SLOTS, "too many slots")
    sites = problem["sites"]
    require(type(sites) is list and len(sites) > 0, "expected sites")
    limit(len(sites) <= MAX_ROOTS, "too many sites")
    points = []
    for site in sites:
        require(type(site) is list and len(site) in (2, 3), "expected [a,m] or [a,b,m]")
        points.append((coordinate(site[0]), coordinate(site[1]) if len(site) == 3 else Q(0)))
    m = tuple(integer(z[-1], 1) for z in sites)
    n = sum(m)
    limit(n <= MAX_ROOTS, "too many root occurrences")
    require(n <= k * q, "insufficient capacity")
    degrees = None
    if "degrees" in problem:
        degrees = vector(problem["degrees"], k)
        require(max(degrees) <= q and sum(degrees) == n, "infeasible prescribed degrees")
    require(type(rows) in (list, tuple) and len(rows) == k, "number of slots")
    chosen = tuple(vector(u, len(m)) for u in rows)
    require(tuple(map(sum, zip(*chosen))) == m, "wrong site totals")
    sizes = tuple(map(sum, chosen))
    require(max(sizes) <= q and (degrees is None or sizes == degrees), "wrong slot degrees")
    return k, min(q, n), tuple(points), m, degrees, chosen


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i + j] += u * v
    return tuple(c)


def factor(a, b):
    """Clear the positive scale of |2t-1-a-ib|^2 in the homogeneous basis."""
    d = lcm(a.denominator, b.denominator)
    x, y = int(a * d), int(b * d)
    poly = ((d + x) ** 2 + y * y, 2 * (x * x + y * y - d * d), (d - x) ** 2 + y * y)
    g = gcd(*poly)
    return tuple(v // g for v in poly)


def expand(factors, row):
    poly = (1,)
    for p, r in zip(factors, row):
        for _ in range(r):
            poly = multiply(poly, p)
    return poly


def at(poly, t):
    """Evaluate homogeneous coefficients at t using one common denominator."""
    x, d = t.numerator, t.denominator
    y = d - x
    n = len(poly) - 1
    return Q(sum(c * x**i * y ** (n - i) for i, c in enumerate(poly)), d**n)


def split(values):
    """Exact de Casteljau split on controls scaled in advance by a power of two."""
    l, r = [values[0]], [values[-1]]
    while len(values) > 1:
        values = [(a + b) >> 1 for a, b in pairwise(values)]
        l.append(values[0])
        r.append(values[-1])
    return l, r[::-1]


@cache
def controls(d):
    binom = [comb(d, i) for i in range(d + 1)]
    scale = lcm(*binom)
    return scale, tuple(scale // b for b in binom)


def maximum(poly, bits):
    """Relative enclosure of max P on [0,1], with P nonnegative."""
    d = len(poly) - 1
    scale, weights = controls(d)
    coeff = [u * w for u, w in zip(poly, weights)]
    low = max(coeff[0], coeff[-1])
    if low == max(coeff):
        return (Q(low, scale),) * 2
    # On a cell of length h the controls differ from its left value
    # by at most 16**d * h * max(P), by interpolation (the small-checker section of README.md).
    depth = bits + 4 * d + 2
    shift = d * depth
    scale <<= shift
    low <<= shift
    initial = [u << shift for u in coeff]
    cells = [(-max(initial), depth, initial)]
    while cells:
        neg, left, values = heappop(cells)
        high = -neg
        if (high - low) << bits <= low:
            return Q(low, scale), Q(max(high, low), scale)
        require(left > 0, "inconsistent Bernstein depth")
        a, b = split(values)
        low = max(low, a[-1])
        for child in (a, b):
            top = max(child)
            if top > low:
                heappush(cells, (-top, left - 1, child))
    require(low > 0, "zero lower norm")
    return (Q(low, scale),) * 2


def ordinary(poly):
    """Homogeneous coefficients to integer power coefficients on [0,1]."""
    d = len(poly) - 1
    result = [0] * (d + 1)
    for i, c in enumerate(poly):
        for j in range(d - i + 1):
            result[i + j] += (-1) ** j * comb(d - i, j) * c
    return tuple(result)


def primitive(p):
    a = list(p)
    while a and not a[-1]:
        a.pop()
    if not a:
        return ()
    g = gcd(*a) * (1 if a[-1] > 0 else -1)
    return tuple(x // g for x in a)


def derivative(p):
    return tuple(i * c for i, c in enumerate(p) if i)


def poly_gcd(a, b):
    a, b = primitive(a), primitive(b)
    while b:
        while len(a) >= len(b):
            c, d = a[-1], b[-1]
            r = [x * d for x in a]
            off = len(a) - len(b)
            for j, x in enumerate(b):
                r[off + j] -= c * x
            a = primitive(r)
        a, b = b, a
    return a


def square_free(p):
    p = primitive(p)
    g = poly_gcd(p, derivative(p))
    if len(g) <= 1:
        return p
    r = list(p)
    quotient = []
    for i in range(len(p) - len(g), -1, -1):
        c, rest = divmod(r[i + len(g) - 1], g[-1])
        require(rest == 0, "nonintegral polynomial quotient")
        quotient.append(c)
        for j, v in enumerate(g):
            r[i + j] -= c * v
    require(not any(r), "polynomial remainder")
    return tuple(reversed(quotient))


def roots(poly, depth):
    """Yield intervals certified to contain a root in (0,1)."""
    p = square_free(poly)
    n = len(p) - 1
    if n < 1:
        return
    _, w = controls(n)
    initial = [
        sum(p[i] * comb(j, i) * w[i] for i in range(j + 1)) << (n * depth) for j in range(n + 1)
    ]
    stack = [(0, 1, initial, depth)]
    while stack:
        j, d, values, left = stack.pop()
        if min(values) >= 0 or max(values) <= 0:
            continue
        if not left:
            if values[0] * values[-1] < 0:
                yield Q(j, d), Q(j + 1, d)
            continue
        a, b = split(values)
        if a[-1] == 0:
            yield (Q(2 * j + 1, 2 * d),) * 2
        stack.append((2 * j, 2 * d, a, left - 1))
        stack.append((2 * j + 1, 2 * d, b, left - 1))


def critical_values(p):
    """Square-free polynomial vanishing on every possible maximum value.

    Given D=P' of degree m with primitive leading coefficient a, use the
    monic integral polynomial H(y)=a^(m-1)D(y/a) and Q(y)=a^d P(y/a).
    Newton identities applied twice give the polynomial of critical values.
    """
    d = len(p) - 1
    f = primitive(derivative(p))
    a, m = f[-1], len(f) - 1
    h = tuple(c * a ** (m - i - 1) for i, c in enumerate(f[:-1])) + (1,)
    q = tuple(c * a ** (d - i) for i, c in enumerate(p))

    def mod_h(x):
        t = list(x)
        while len(t) > m:
            v = t.pop()
            start = len(t) - m
            for i, c in enumerate(h[:-1]):
                t[start + i] -= v * c
        return tuple(t)

    # trace[j] is the sum of the j-th powers of the roots of H.
    trace = [m]
    for j in range(1, m):
        trace.append(-j * h[m - j] - sum(h[m - i] * trace[j - i] for i in range(1, j)))
    powers = [0]
    v = (1,)
    coeff = [1]
    q = mod_h(q)
    for j in range(1, m + 1):
        v = mod_h(multiply(v, q))
        powers.append(sum(x * y for x, y in zip(v, trace)))
        c, rem = divmod(-sum(coeff[j - i] * powers[i] for i in range(1, j + 1)), j)
        require(rem == 0, "nonintegral Newton coefficient")
        coeff.append(c)
    c = primitive(tuple(x * a ** (d * i) for i, x in enumerate(reversed(coeff))))
    return square_free(multiply(multiply(c, (-p[0], 1)), (-sum(p), 1)))


def value_range(p, l, h):
    """Interval Horner evaluation for nonnegative arguments."""
    low = high = Q(0)
    for c in reversed(p):
        low = c + low * (l if low >= 0 else h)
        high = c + high * (h if high >= 0 else l)
    return low, high


def isolated_peak(poly, l, h, lower, depth):
    """Show one certified stationary point dominates all other cells.

    A rise followed by a fall in the Bernstein controls forces a unique
    interior maximum if the derivative vanishes inside the cell.
    """
    d = len(poly) - 1
    den, weights = controls(d)
    numerator = d * depth
    threshold = (lower.numerator * (den << numerator)) // lower.denominator
    first = [(c * w) << numerator for c, w in zip(poly, weights)]
    symmetric = poly == poly[::-1]
    todo = [(first, 0, 1, depth)]
    while todo:
        curve, j, t, budget = todo.pop()
        if max(curve) <= threshold:
            continue
        inside = j < l * t and h * t < j + 1
        if symmetric:
            inside = inside or (t - j - 1 < l * t and h * t < t - j)
        if inside:
            signs = [x < y for x, y in pairwise(curve) if x != y]
            if signs and signs[0] and not signs[-1] and all(x >= y for x, y in pairwise(signs)):
                continue
        if not budget or max(curve[0], curve[-1]) > threshold:
            return False
        a, b = split(curve)
        todo.extend(((a, 2 * j, 2 * t, budget - 1), (b, 2 * j + 1, 2 * t, budget - 1)))
    return True


def row_codes(cap, d):
    """Submultisets of degree d using the first remaining column."""
    suffix = [0]
    for _, v in reversed(cap):
        suffix.append(suffix[-1] + v)

    def fill(i, left, code, copies):
        if left == 0:
            yield code, copies
            return
        place, available = cap[i]
        start = max(int(i == 0), left - suffix[len(cap) - i - 1])
        for h in range(start, min(available, left) + 1):
            next_count = min(copies, available // h) if h else copies
            yield from fill(i + 1, left - h, code + h * place, next_count)

    yield from fill(0, d, 0, MAX_SLOTS)


def audit(problem, rows, bits=52):
    """Enclose K^2 for an allocation and the true minimum. See the small-checker section of README.md.

    Fractions in 'chosen' and 'minimum' are inclusive rational bounds.
    'exact' means the supplied assignment is certified globally optimal.
    'better' is a provably cheaper allocation when found, otherwise None.
    """
    k, q, z, counts, degrees, chosen = parse(problem, rows, bits)
    # A short column first reduces the number of repeated anchors.
    order = sorted(range(len(z)), key=counts.__getitem__)
    z = tuple(z[i] for i in order)
    m = tuple(counts[i] for i in order)
    n, total = sum(m), len(m)
    F = tuple(factor(x, y) for x, y in z)
    free = degrees is None
    distinct = max(m) == 1
    radix = [1]
    for v in m:
        radix.append(radix[-1] * (v + 1))
    full = radix.pop() - 1
    chosen_ids = tuple(sum(row[i] * w for i, w in zip(order, radix)) for row in chosen)
    slots = k if free else tuple(sorted(degrees))
    start = (full, slots, 0)

    def decode(code):
        return tuple((code // w) % (v + 1) for w, v in zip(radix, m))

    def arrange(ids):
        output = []
        for code in ids:
            row = [0] * total
            for j, v in zip(order, decode(code)):
                row[j] = v
            output.append(row)
        output.extend([[0] * total for _ in range(k - len(output))])
        if free:
            return output
        by_degree = {}
        for row in output:
            by_degree.setdefault(sum(row), []).append(row)
        return [by_degree[d].pop() for d in degrees]

    work = bits + k.bit_length() + 6
    prefix = work + 3
    step = 2 * (2 * n - 1).bit_length()
    prices = {}

    def cost(code):
        # All rows of degree r use denominator 2**(prefix+step*r).
        if code in prices:
            return prices[code]
        limit(len(prices) < MAX_ROWS, "row limit")
        u = decode(code)
        r = sum(u)
        poly = expand(F, u)
        live = [(x, count) for x, count in zip(z, u) if count]
        if len(live) == 2 and all(not y for ((_, y), _) in live):
            ((a, _), v), ((b, _), w) = live
            t = (1 + (v * b + w * a) / r) / 2
            peak = max(Q(poly[0]), Q(poly[-1]))
            if 0 < t < 1:
                peak = max(peak, at(poly, t))
            lo = hi = peak
        else:
            lo, hi = maximum(poly, work)
        shift = prefix + step * r
        l = (lo.numerator << shift) // lo.denominator
        h = -((-hi.numerator << shift) // hi.denominator)
        require(0 < l <= h, "invalid row bounds")
        prices[code] = (l, h, lo if lo == hi else None)
        return prices[code]

    @cache
    def sizes(left, need):
        if free:
            return tuple(
                (d, left, left - 1)
                for d in range(max(1, need - (left - 1) * q), min(need, q) + 1)
            )
        return tuple(
            (d, left.count(d), left[:j] + left[j + 1 :])
            for j, d in enumerate(left)
            if d and (not j or d != left[j - 1])
        )

    def actions(code, left, previous):
        if distinct:
            anchor = code & -code
            rest = [w for w in radix if code & w and w != anchor]
            for d, ways, after in sizes(left, code.bit_count()):
                for subset in combinations(rest, d - 1):
                    u = anchor + sum(subset)
                    yield (code - u, after, 0), u, 1, ways
            return
        counts = decode(code)
        live = [(a, b) for a, b in zip(radix, counts) if b]
        anchor = live[0][0]
        need = sum(counts)
        for d, ways, after in sizes(left, need):
            for u, cap in row_codes(live, d):
                if u <= previous:
                    continue
                if free and q > d:
                    cap = min(cap, (left * q - need) // (q - d))
                for repeat in range(1, min(ways, cap) + 1):
                    remainder = code - repeat * u
                    if repeat == 1:
                        nxt = after
                    elif free:
                        nxt = left - repeat
                    else:
                        a = left.index(d)
                        nxt = left[:a] + left[a + repeat :]
                    # The anchor survives iff the remainder is not a
                    # multiple of the following column's place value.
                    floor = u if remainder % radix_next[anchor] else 0
                    yield (remainder, nxt, floor), u, repeat, comb(ways, repeat)

    radix_next = dict(zip(radix, radix[1:] + [full + 1]))
    states = edges = 0

    @cache
    def visit(code, left, previous):
        nonlocal states, edges
        states += 1
        limit(states <= MAX_STATES, "state limit")
        if not code:
            remaining = left if free else len(left)
            empty = 1 << (prefix * remaining)
            return 1, 1, empty, empty, ()
        if previous >= code:
            return 0, 0, None, None, None
        count = labeled = 0
        low = high = best = None
        for child, u, h, ways in actions(code, left, previous):
            edges += 1
            limit(edges <= MAX_EDGES, "transition limit")
            weight, fine, l, r, labels = visit(*child)
            if not weight:
                continue
            count += weight
            labeled += ways * fine
            a, b, _ = cost(u)
            l *= a if h == 1 else a**h
            r *= b if h == 1 else b**h
            if low is None or l < low:
                low = l
            if high is None or r < high:
                high = r
                best = (u,) * h + labels
        return count, labeled, low, high, best

    @cache
    def shape(code, reflect=True):
        # Homogeneous primitive quadratics agree for conjugates.
        # Reflection reverses their coefficients.
        counts = Counter()
        for t, r in zip(F, decode(code)):
            if r:
                counts[t] += r
        g = gcd(*counts.values())
        s = tuple(sorted((p, e // g) for p, e in counts.items()))
        if reflect:
            s = min(s, tuple(sorted((p[::-1], e) for p, e in s)))
        return s, g

    def signature(ids):
        rational = Q(1)
        unknown = Counter()
        for i in ids:
            _, _, a = cost(i)
            if a is not None:
                rational *= a
            else:
                tag, r = shape(i)
                unknown[tag] += r
        return rational, unknown

    @cache
    def coefficients(i):
        return ordinary(expand(F, decode(i)))

    @cache
    def values_derivative(i):
        return derivative(critical_values(coefficients(i)))

    def at_peak(i, l, h):
        p = coefficients(i)
        a, b, point = cost(i)
        if point is not None:
            low = high = point
        else:
            den = 1 << (prefix + step * ((len(p) - 1) // 2))
            low, high = Q(a, den), Q(b, den)
        a, b = value_range(p, l, h)
        if b < low:
            return False
        if a >= high:
            return True
        if isolated_peak(expand(F, decode(i)), l, h, max(Q(0), a), work + 4 * n + 24):
            return True
        # A more expensive optional test when the row has tied peaks.
        if len(p) > 17 or max(abs(v).bit_length() for v in p) > 1024:
            return False
        left, right = value_range(values_derivative(i), max(a, 0), high)
        return left > 0 or right < 0

    def common(ids):
        unique = {x for x in ids if x}
        if len({shape(i, False)[0] for i in unique}) == 1:
            return True
        if any(all(at_peak(i, t, t) for i in unique) for t in (Q(0), Q(1))):
            return True
        g = ()
        for i in sorted(unique, key=lambda i: len(coefficients(i))):
            g = poly_gcd(g, derivative(coefficients(i)))
            if len(g) == 1:
                return False
        depth = work + 4 * n + 24
        return any(all(at_peak(i, a, b) for i in unique) for a, b in roots(g, depth))

    overall = cost(full)
    reference = 1 << (prefix * (k - 1))

    def divide(l, h):
        return max(Q(1), Q(l, overall[1] * reference)), Q(h, overall[0] * reference)

    def pack(ids):
        entries = tuple(map(cost, ids))
        empty = 1 << (prefix * (k - len(ids)))
        return (empty * prod(v[0] for v in entries), empty * prod(v[1] for v in entries))

    def enclose(ids):
        l, h = divide(*pack(ids))
        if overall[2] is not None and all(cost(i)[2] is not None for i in ids):
            l = h = prod(cost(i)[2] for i in ids) / overall[2]
        if l == 1 and h > 1 and common(ids):
            h = Q(1)
        return l, h

    def power_plan():
        # If the slots can each hold a whole number of identical
        # subproducts, all factors have a common maximum.
        g = gcd(*counts)
        size = n // g
        if free:
            if k * (q // size) < g:
                return None
            parts = [min(q // size, max(0, g - i * (q // size))) for i in range(k)]
        else:
            if any(d % size for d in degrees):
                return None
            parts = [d // size for d in degrees]
        return [[u * (v // g) for v in counts] for u in parts]

    count, labeled, l, h, best = visit(*start)
    require(count > 0 and best is not None, "no feasible tables")
    minimum = divide(l, h)
    selected = enclose(chosen_ids)
    near = 0
    better = None

    def excludes_others(candidate):
        key = signature(candidate)
        target = pack(candidate)[1]

        def inspect(state, ids, lower):
            nonlocal near, better
            ways, _, lo, _, _ = visit(*state)
            if not ways or lower * lo >= target:
                return True
            near += 1
            if near > MAX_TIES:
                return False
            if not state[0]:
                a, b = signature(ids)
                if b == key[1] and a < key[0]:
                    # The unknown products cancel, even if the normalized
                    # enclosures overlap at this precision.
                    better = arrange(ids)
                return b == key[1] and a >= key[0]
            for nxt, u, r, _ in actions(*state):
                # A row in a dead branch need not have a cached price.
                if visit(*nxt)[0] and not inspect(nxt, ids + (u,) * r, lower * cost(u)[0] ** r):
                    return False
            return True

        return inspect(start, (), 1)

    exact = selected[1] <= minimum[0] or (
        selected[0] <= minimum[1] and excludes_others(chosen_ids)
    )
    if exact:
        minimum = selected = (max(minimum[0], selected[0]), min(minimum[1], selected[1]))
        witness = [list(u) for u in chosen]
    else:
        upper = enclose(best)
        minimum = (minimum[0], min(minimum[1], upper[1], selected[1]))
        witness = arrange(best)
        if selected[1] < upper[1]:
            witness = [list(u) for u in chosen]
        if minimum[0] == 1 < minimum[1]:
            simple = power_plan()
            if simple is not None:
                minimum = (Q(1), Q(1))
                witness = simple
    if selected[0] > minimum[1]:
        better = [row[:] for row in witness]
    require(not exact or better is None, "conflicting comparisons")
    for left, right in (selected, minimum):
        require(
            1 <= left <= right and (right - left) * (1 << bits) <= left,
            "insufficient precision",
        )
    result = {
        "tables": count,
        "labeled_tables": labeled,
        "chosen": selected,
        "minimum": minimum,
        "exact": exact,
        "chosen_unit": selected[1] == 1,
        "minimum_unit": minimum[1] == 1,
        "witness": witness,
        "better": better,
        "states": states,
        "transitions": edges,
        "row_norms": len(prices),
    }
    # Release the large recursive cache immediately in batched studies.
    visit.cache_clear()
    prices.clear()
    return result
