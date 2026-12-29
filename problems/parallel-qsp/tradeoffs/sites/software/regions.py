"""Direct vertex checks of all three exceptional finite profile rules.

The affine forms have integer coefficients. Each feasible vertex is
represented by a primitive homogeneous integer vector (d, dx_1, ...).
The checks read no other code and include all equality faces.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


class Form(tuple):
    """Entry zero is constant. All inequalities have form f >= 0."""

    def __add__(self, other):
        if type(other) is int:
            other = (other,) + (0,) * (len(self) - 1)
        return Form(a + b for a, b in zip(self, other, strict=True))

    __radd__ = __add__

    def __neg__(self):
        return Form(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, n):
        require(type(n) is int)
        return Form(n * a for a in self)

    __rmul__ = __mul__

    def at(self, x):
        return sum(a * b for a, b in zip(self, x, strict=True))


def variables(n):
    return [Form(int(i == j) for i in range(n + 1)) for j in range(1, n + 1)]


def intersection(rows):
    """Fraction-free Gauss-Jordan on affine equalities."""
    n = len(rows)
    m = [list(r) for r in rows]
    for a in range(n):
        j = a + 1
        where = next((u for u in range(a, n) if m[u][j]), None)
        if where is None:
            return None
        m[a], m[where] = m[where], m[a]
        pivot = m[a]
        for i in range(n):
            if i == a or not m[i][j]:
                continue
            row = m[i]
            top, bottom = pivot[j], row[j]
            m[i] = [top * x - bottom * y for x, y in zip(row, pivot, strict=True)]
    den = lcm(*(m[i][i + 1] for i in range(n)))
    sol = [den] + [-m[i][0] * den // m[i][i + 1] for i in range(n)]
    common = gcd(*sol)
    return tuple(s // common for s in sol)


def vertices(forms):
    n = len(forms[0]) - 1
    seen = set()
    for rows in combinations(forms, n):
        x = intersection(rows)
        if x is None or x in seen:
            continue
        seen.add(x)
        require(all(a.at(x) == 0 for a in rows))
        if all(a.at(x) >= 0 for a in forms):
            yield x


def three():
    # H is represented in thirds to keep the coefficients integral.
    y, z, a, b, p = [3 * v for v in variables(5)]
    x, g, r = -y - z, a - b, y + z
    zero = 0 * y
    count = [0] * 5
    worst = [None] * 5
    first = (zero, 6 - a, 6 + 2 * a)
    second = (zero, 6 - b, 6 + 2 * b)
    for H, band in ((zero + 6, [p, 9 - p]), (2 * variables(5)[4], [p - 9, 18 - p])):
        domain = [*band, y - x, z - y, p + x - z, 3 - a, a - b, b]
        branches = (
            (6 - H + g - z, (2 * g, zero, -g)),
            (H - 2 * a + b - y, (6 - a, 2 * g, -6 + b)),
            (H + a - 2 * b - r, (2 * g, zero, -g)),
            (H - p + 6 + b - z, (6 - a, 2 * a + b - p, p - 6 - 2 * b)),
            (zero, (6 + 2 * a, -6 + b, -a - 2 * b)),
        )
        for row, (test, inc) in enumerate(branches):
            extra = (0, -1, 1) if row == 3 else (0, 0, 0)
            require(
                any(
                    tuple(u[i] - v[i] + extra[i] * p for i in range(3)) == inc
                    for u in permutations(first)
                    for v in permutations(second)
                ),
                "increments cannot be realized",
                row,
            )
            vals = [d + q for d, q in zip((x, y, z), inc, strict=True)]
            for arg in vertices(domain + [test]):
                count[row] += 1
                lower, upper = (a - H).at(arg), (H - b).at(arg)
                diffs = [v.at(arg) for v in vals]
                target = (12 + H).at(arg)
                cost = (12 + b).at(arg) + sum(max(0, d) for d in diffs)
                require(min(diffs) >= lower and max(diffs) <= upper, row, arg, diffs)
                require(cost <= target, row, arg, cost, target)
                gap = F(target - cost, 3 * arg[0])
                worst[row] = gap if worst[row] is None else min(gap, worst[row])
            domain.append(-test)
    print(
        "k=3 branch vertices across two bands",
        count,
        "smallest slack",
        *(str(v) for v in worst),
    )


def shape(v, p):
    zero = v[0] * 0
    s = [zero] + list(v) + [zero]
    k = len(s) - 1
    x = [s[k - j] - s[k - j - 1] for j in range(k)]
    return x, [p + x[0] - x[-1]] + [x[i] - x[i - 1] for i in range(1, k)]


def profile(k, a):
    return tuple(max(i, 2 * a * (i >= a)) for i in range(k))


def costs(x, pi, rho, start=0):
    k = len(x)
    pi, rho = tuple(map(int, pi)), tuple(map(int, rho))
    require(set(pi) == set(rho) == set(range(k)))
    for a, b in product(range(start, k), repeat=2):
        u, v = profile(k, a), profile(k, b)
        yield sum(max(x[j] + u[pi[j]], v[rho[j]]) for j in range(k))


def four():
    p, s1, s2, s3 = variables(4)
    x, domain = shape((s1, s2, s3), p)
    routes = (("1230", "0231", (0, 0, 0, 0)), ("2103", "3012", (1, 0, 0, -1)))
    table = {
        (0, 0): (12, 12, 12, 12, None),
        (2, 0): (12, F(23, 2), 12, F(23, 2), None),
        (2, 1): (None, None, 12, None, None),
        (4, 0): (12, 12, None, 12, 12),
        (4, 1): (None, 12, 12, 12, 12),
        (8, 0): (12, 14, None, 14, 14),
        (8, 1): (None, 15, 16, 15, 16),
    }
    count = 0
    for band, cut in (([p, 4 - p], 2 - s2), ([p - 4, 8 - p], p - 2 * s2)):
        for rule, (pi, rho, extra) in enumerate(routes):
            for point in vertices([*domain, *band, cut if rule == 0 else -cut]):
                count += 1
                u = F(p.at(point), point[0])
                y = [F(d.at(point), point[0]) + u * t for d, t in zip(x, extra, strict=True)]
                require(max(costs(y, pi, rho, 1)) <= max(12, 8 + u), "k=4", point, rule)
    entries = 0
    for (p, r), row in table.items():
        pi, rho, extra = routes[r]
        vs = [[p * (F(i, 4) - int(j < i)) for j in range(4)] for i in range(4)]
        vs.append([v / 2 for v in vs[2]])
        for point, expected in zip(vs, row, strict=True):
            if expected is not None:
                y = [d + p * t for d, t in zip(point, extra, strict=True)]
                require(max(costs(y, pi, rho, 1)) == expected, "k=4 table", p, r, point)
                entries += 1
    print("k=4 vertices across two bands", count, "table entries", entries)


def six():
    dash = None
    rows = [
        ([dash, (0, 3), dash, dash], "243501", "043512", 8),
        ([(0, 4), (3, 4), (0, 4), (0, 3)], "251340", "041352", 27),
        ([(0, 4), (3, 4), (0, 4), (3, 5)], "340152", "041253", 19),
        ([(0, 4), (3, 4), (4, 6), dash], "350124", "041235", 17),
        ([(0, 4), (4, 6), (0, 6), dash], "351240", "041352", 22),
        ([(4, 8), (3, 6), (0, 6), dash], "325401", "105423", 17),
        ([dash, (3, 6), (6, 8), dash], "520143", "301254", 8),
        ([dash, (6, 9), (0, 5), dash], "235041", "024153", 12),
        ([(0, 5), (6, 9), (5, 6), dash], "235401", "014523", 20),
        ([(0, 5), (6, 9), (6, 8), dash], "521034", "301245", 12),
        ([(5, 8), (6, 7), (5, 8), dash], "521034", "301245", 16),
        ([(5, 8), (7, 9), (5, 6), dash], "235014", "014235", 14),
        ([(5, 8), (7, 8), (6, 8), dash], "351024", "140235", 13),
        ([(5, 8), (8, 9), (6, 8), dash], "235014", "014235", 6),
    ]
    s = variables(5)
    x, domain = shape(s, 6)
    domain.append(s[-1] - s[0])
    boxes = set()
    checks = 0
    hits = []
    for intervals, pi, rho, expected in rows:
        ranges = []
        forms = domain.copy()
        for j, bounds in enumerate(intervals, 2):
            if bounds is not None:
                lo, hi = bounds
                forms.extend((s[j - 1] - lo, hi - s[j - 1]))
                ranges.append(range(lo, hi))
            else:
                ranges.append(range(j * (6 - j)))
        boxes.update(product(*ranges))
        seen = 0
        high = F(0)
        for point in vertices(forms):
            seen += 1
            y = [F(d.at(point), point[0]) for d in x]
            values = list(costs(y, pi, rho))
            checks += len(values)
            high = max(high, max(values))
        require(seen == expected and high == 27, intervals, seen, high)
        hits.append(seen)
    require(len(boxes) == 8 * 9 * 8 * 5 and checks == 7596)
    print("k=6 row counts", hits, "unit boxes", len(boxes), "profile comparisons", checks)


if __name__ == "__main__":
    three()
    four()
    six()
