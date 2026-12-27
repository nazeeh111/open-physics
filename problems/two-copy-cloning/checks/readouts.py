"""Exact checks for the two-copy bound with commuting computational readouts.

All entries are formed in the cubic field Q(s). No SDP software is needed.
Run with Python 3.10 or later, from any directory. An optional argument
points to a standalone copy of readouts.tex.
"""

from itertools import permutations, product
from math import comb, gcd
from pathlib import Path
import sys


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def positive(a):
    """Leading minors by fraction-free elimination without pivoting."""
    n = len(a)
    require(all(len(row) == n for row in a), "square")
    require(a == list(map(list, zip(*a))), "symmetric")
    previous = 1
    while a:
        pivot = a[0][0]
        require(pivot > 0, "positive pivot")
        new = []
        for row in a[1:]:
            entries = []
            for x, y in zip(row[1:], a[0][1:], strict=True):
                u, rem = divmod(pivot * x - row[0] * y, previous)
                require(rem == 0, "exact division")
                entries.append(u)
            new.append(entries)
        previous, a = pivot, new
    return n


def integer_bound(v):
    scale = v["unit"]
    require(scale == 10**10, "unit")
    target = 51972456800
    require(v["target"] == target, "target")
    e, f, z = v["E"], v["F"], v["fill"]
    g, l, c, y = v["G"], v["L"], v["C"], v["Y"]
    k, r, p = v["k"], v["r"], v["P"]
    bits = (0, 1)
    four = range(4)
    eight = range(8)
    minors = 0
    for a, t in product(eight, bits):
        i = 2 * (a // 2)
        b = scale - g[t][i][i + 1]
        minors += positive(
            [[e[a][t] - g[t][i][i], b], [b, f[a][t] - g[t][i + 1][i + 1]]]
        )
        require(z[a] > l[a // 2][a // 2], "unused cost")
    for h in four:
        for i, j in product(four, repeat=2):
            require(c[h][i][j] == -c[h ^ 3][i ^ 1][j ^ 1], "opposite signs")
        minors += positive([[l[i][j] + c[h][i][j] for j in four] for i in four])
        for t in bits:
            m = [row[:] for row in g[t]]
            for i, j in product(four, repeat=2):
                m[2 * i][2 * j] += y[h][t]
                m[2 * i + 1][2 * j + 1] += c[h][i][j]
            minors += positive(m)
    require(minors == 112, "minor count")

    def at(table, a, b, x, d):
        return table[8 * a + 4 * b + 2 * x + d]

    for a, b, x, d in product(bits, repeat=4):
        for t, u in (
            (at(r, a, b, x, d), at(r, b, a, d, x)),
            (at(k, a, b, x, d), at(k, d, x, b, a)),
        ):
            require(t > 0 and t * u > scale**2, "edge")
        require(at(k, a, b, x, d) == at(k, b, a, d, x), "position symmetry")
        require(at(r, a, b, x, d) == at(r, x, d, a, b), "player symmetry")

    def endpoint(a, b, i, j, x, d):
        cost = at(k, a, b, x, d) if i == j == 0 else 0
        if i == a:
            u = 4 * a + 2 * j + (b ^ j)
            cost += f[u][x ^ i] if d == j else z[u]
        if j == b:
            u = 4 * b + 2 * i + (a ^ i)
            cost += f[u][d ^ j] if x == i else z[u]
        return cost

    ends = []
    for a, b in product(bits, repeat=2):
        ends.append(
            sum(
                max(endpoint(a, b, i, j, x, d) for x, d in product(bits, repeat=2))
                for i, j in product(bits, repeat=2)
            )
        )

    def transfer(a, b):
        if b < 2:
            return e[a][b]
        if b < 4:
            return y[a % 4][3 - b]
        return 0

    pot = [p[0], p[1], -p[1], -p[0], p[2], p[3], -p[3], -p[2]]
    mixed = []
    for a, b in product(eight, repeat=2):
        fee = transfer(a, b) + transfer(b, a) - pot[a] - pot[b]
        if a % 2 == b % 2 == 0:
            fee += r[2 * a + b // 2]
        mixed.append(4 * fee)
    require(max(ends + mixed) < target, "budgets")
    require((4 * scale + target) * 10**9 == 16 * scale * 574827855, "decimal")
    return minors, max(ends), max(mixed)


def bracket(n):
    # s is the unique root above 5. The polynomial is increasing there.
    def value(x):
        return x**3 - 2 * x * x * n - 17 * x * n * n + 2 * n**3

    a, b = 5 * n, 6 * n
    while b - a > 1:
        c = (a + b) // 2
        if value(c) < 0:
            a = c
        else:
            b = c
    require(value(a) < 0 < value(b), "root")
    return a, b


DEN = 10**180
LOW, HIGH = bracket(DEN)


def field(x):
    return x if isinstance(x, Field) else Field(x)


class Field:
    """The element (a + b*s + c*s^2) / d, with positive denominator."""

    def __init__(self, a=0, b=0, c=0, d=1):
        if d == 0:
            raise ZeroDivisionError
        g = gcd(a, b, c, d) * (1 if d > 0 else -1)
        self.a, self.b, self.c, self.d = a // g, b // g, c // g, d // g

    def __add__(self, y):
        x, y = self, field(y)
        return Field(
            x.a * y.d + y.a * x.d,
            x.b * y.d + y.b * x.d,
            x.c * y.d + y.c * x.d,
            x.d * y.d,
        )

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b, -self.c, self.d)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        x, y = self, field(y)
        fourth = x.c * y.c
        third = x.b * y.c + x.c * y.b + 2 * fourth
        return Field(
            x.a * y.a - 2 * third,
            x.a * y.b + x.b * y.a - 2 * fourth + 17 * third,
            x.a * y.c + x.b * y.b + x.c * y.a + 17 * fourth + 2 * third,
            x.d * y.d,
        )

    __rmul__ = __mul__

    def inverse(self):
        # Multiplication by x on the basis 1,s,s^2, with denominator cleared.
        a, b, c = self.a, self.b, self.c
        e, f, g = -2 * c, a + 17 * c, b + 2 * c
        h, j, k = -2 * g, e + 17 * g, f + 2 * g
        u, v, w = f * k - j * g, j * c - b * k, b * g - f * c
        out = Field(u * self.d, v * self.d, w * self.d, a * u + e * v + h * w)
        require(self * out == 1, "inverse")
        return out

    def __truediv__(self, y):
        return self * field(y).inverse()

    def __eq__(self, y):
        x, y = self, field(y)
        return (x.a, x.b, x.c, x.d) == (y.a, y.b, y.c, y.d)

    def sign(self):
        if self == 0:
            return 0
        b, c = self.b, self.c
        a = self.a * DEN * DEN
        lo = a + min(b * LOW, b * HIGH) * DEN + min(c * LOW**2, c * HIGH**2)
        hi = a + max(b * LOW, b * HIGH) * DEN + max(c * LOW**2, c * HIGH**2)
        require(lo > 0 or hi < 0, "sign")
        return 1 if lo > 0 else -1

    def __repr__(self):
        return f"({self.a},{self.b},{self.c})/{self.d}"


S = Field(0, 1)
ONE = Field(1)
ZERO = Field()
t = 2 * S.inverse()
w = 4 * (S - 1).inverse()
h = (S - 1) / 4
require(w * h == 1 and 4 * w == S - 1 - t, "cubic identities")
BITS = range(2)
FOUR = range(4)
EIGHT = range(8)


def psd(matrix, label):
    """Exact Schur complements. A zero pivot must have a zero row."""
    a = matrix
    require(a == list(map(list, zip(*a))), ("symmetry", label))
    rank = 0
    while a:
        x = a[0][0]
        if x == 0:
            require(all(y == 0 for y in a[0]), ("zero pivot row", label, len(a)))
            a = [row[1:] for row in a[1:]]
        else:
            require(field(x).sign() == 1, ("pivot", label, len(a)))
            rank += 1
            y = field(x).inverse()
            a = [
                [m - b * y * row[0] for m, b in zip(row[1:], a[0][1:])] for row in a[1:]
            ]
    return rank


def leading(a, n):
    """Leibniz formula for a minor of order at most four."""
    value = ZERO
    for p in permutations(range(n)):
        parity = sum(p[i] > p[j] for j in range(n) for i in range(j))
        term = ONE if parity % 2 == 0 else -ONE
        for j in range(n):
            term *= a[j][p[j]]
        value += term
    return value


def bernstein(values):
    """Recover degree-n Bernstein coefficients at nodes i/n."""
    n = len(values) - 1
    rows = [
        [Field(comb(n, k) * i**k * (n - i) ** (n - k)) for k in range(n + 1)]
        + [values[i] * n**n]
        for i in range(n + 1)
    ]
    for j in range(n + 1):
        u = rows[j][j].inverse()
        rows[j] = [u * x for x in rows[j]]
        for i in range(n + 1):
            if i != j:
                rows[i] = [a - rows[i][j] * b for a, b in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def decode(x, d):
    if isinstance(x, int):
        return Field(x, d=d)
    return [decode(a, d) for a in x]


def read(table):
    require(table["unit"] == 10**10, "scale")
    return {k: decode(v, table["unit"]) for k, v in table.items() if k != "unit"}


def index(a, c, b, d):
    return 8 * a + 4 * c + 2 * b + d


def edge_data(table, mode):
    # Recover the exact prices at contacts.
    v = read(table)
    r, k = v["R"], v["K"]
    for a, c, b, d in product(BITS, repeat=4):
        i = index(a, c, b, d)
        j = index(d, b, c, a) if mode else index(c, a, d, b)
        if i == j:
            r[i] = ONE
        if mode and i == index(b, d, a, c):
            k[0][i] = ONE
    k[0][0] = ONE
    if not mode:
        k[1][0] = ONE
    r[5], r[10] = t, S / 2
    E, F, Y, C, G = [v[x] for x in ("e", "f", "y", "C", "G")]
    for q in BITS:
        a, l = 3 * q, 1 + q
        E[a][q], F[a][q] = w - Y[l][q], h - C[l][a][a]
        m = G[q]
        i = 2 * a
        m[i][i], m[i + 1][i + 1] = E[a][q], F[a][q]
        for b in EIGHT:
            if b == a:
                continue
            j = 2 * b
            m[j][i] = m[i][j] = w * m[j][i + 1] - Y[l][q]
            m[j + 1][i] = m[i][j + 1] = w * (m[j + 1][i + 1] + C[l][b][a])
    H, J, M, T = [v[x] for x in ("H", "J", "M", "T")]
    mp = v["extra"][3]
    for q in BITS:
        a = 3 * q
        J[a][q] = h - (1 - 2 * q) * mp
        mid = M[q][q]
        mid[0] = mid[1] * w - (w - H[a][q])
        mid[2] = mid[1] * h - (1 - 2 * q) * mp
    for a, b in [(0, 0), (1, 3), (2, 2), (3, 1), (4, 4), (7, 7)]:
        T[a][b // 2 % 2] = residual(v, a, b)
    v["nu1"] = (w - H[0][0] - T[0][0] - T[3][0]) / 2
    return v


def residual(v, a, b):
    d = b // 2 % 2
    x = S / 4 + (1 - 2 * d) * v["Q"][b // 4][d ^ (b % 2)]
    if (a | b) % 2 == 0:
        x -= v["R"][2 * a + b // 2]
    if b < 2:
        x -= v["e"][a][b]
    elif b < 4:
        x -= v["y"][a % 4][3 - b]
    if a < 2:
        x -= v["H"][b][a]
    return x


def products(v, mode):
    r, k = v["R"], v["K"]
    for a, c, b, d in product(BITS, repeat=4):
        i = index(a, c, b, d)
        swap = index(c, a, d, b)
        reverse = index(d, b, c, a)
        if mode:
            j, other = reverse, k[0][index(b, d, a, c)]
        else:
            j, other = swap, k[1][reverse]
            for row in k:
                require(row[i] == row[swap], "endpoint symmetry")
        for m, n in [(r[i], r[j]), (k[0][i], other)]:
            require(m.sign() > 0 and (m * n - 1).sign() >= 0, ("price product", i))


def budgets(v, mode):
    def cell(g, a, c, i, j, b, d):
        x = v["K"][g][index(a, c, b, d)] if i == j == 0 else ZERO
        if a == i:
            label = 4 * a + 2 * j + (c ^ j)
            if g == 0:
                x += v["f"][label][b ^ i] if d == j else v["z0"][label]
            else:
                x += v["J"][label][b ^ i] if d == j else v["z1"][j]
        if c == j:
            label = 4 * c + 2 * i + (a ^ i)
            if g == mode:
                x += v["f"][label][d ^ j] if b == i else v["z0"][label]
            else:
                x += v["J"][label][d ^ j] if b == i else v["z1"][i]
        return x

    for g in range(2 - mode):
        for a, c in product(BITS, repeat=2):
            total = ZERO
            for i, j in product(BITS, repeat=2):
                fees = [cell(g, a, c, i, j, b, d) for b, d in product(BITS, repeat=2)]
                top = fees[0]
                for fee in fees[1:]:
                    if (fee - top).sign() > 0:
                        top = fee
                total += top
            require((S - total).sign() >= 0, ("endpoint", g, a, c))
    for a, b in product(EIGHT, repeat=2):
        require(
            (residual(v, a, b) - v["T"][a][b // 2 % 2]).sign() >= 0, ("mixed", a, b)
        )


def free_edge(v):
    g, c, l, y = (v[x] for x in ("G", "C", "L", "y"))
    for i in EIGHT:
        require(l[i][i] == v["z0"][i], "unused diagonal")
        j = 2 * i
        for q in BITS:
            require(
                g[q][j][j] == v["e"][i][q]
                and g[q][j][j + 1] == 1
                and g[q][j + 1][j + 1] == v["f"][i][q],
                "diagonal",
            )
    for t0 in FOUR:
        for i, j in product(EIGHT, repeat=2):
            require(c[t0][i][j] == -c[t0 ^ 3][i ^ 3][j ^ 3], "odd")
        psd([[l[i][j] + c[t0][i][j] for j in EIGHT] for i in EIGHT], ("L", t0))
        for q in BITS:
            a = [row[:] for row in g[q]]
            for i, j in product(EIGHT, repeat=2):
                a[2 * i][2 * j] += y[t0][q]
                a[2 * i + 1][2 * j + 1] += c[t0][i][j]
            rank = psd(a, ("G", t0, q))
            require(rank == 16 - int(t0 == q + 1), ("kernel", t0, q, rank))


def first_layer(v):
    for i, q in product(EIGHT, BITS):
        x, y, z = v["M"][i // 2 % 2][q]
        psd([[v["H"][i][q] - x, 1 - y], [1 - y, v["J"][i][q] - z]], ("mid", i, q))


def matrices(v, end, u, point=False):
    """Use 1-u^2 above and 1 below in place of sqrt(1-u^2).
    This preserves every principal determinant. At a point u = +/-1
    we can instead set both of these entries to zero.
    """
    mn, me, k, mp, nu = v["extra"]
    if point:
        require(u == 1 or u == -1, "point")
        lo = hi = ZERO
        if u == 1:
            m, nu = mp, v["nu1"]
        else:
            m = mn
    else:
        lo, hi = ONE, 1 - u * u
        m = mn + (me - mn) * (1 + u) / (1 + end)

    def psi(z):
        a, b = v["T"][z]
        c, d = v["T"][z ^ 3]
        x = (c + d) / 2
        y = (c - d) / 2 + nu
        return a + x + nu + u * y, y, b + x - nu - u * y

    for q in BITS:
        a, b, c = psi(4 + q)
        yield [[a, hi * b], [lo * b, c]]
        p, r, t0 = psi(q)
        f, g, j = v["M"][0][q]
        x, y, z = v["M"][1][q]
        yield [
            [f + p, g, hi * r, ZERO],
            [g, j + m, ZERO, hi * k],
            [lo * r, ZERO, x + t0, y],
            [ZERO, lo * k, y, z - m],
        ]
    a, c = v["z1"]
    yield [[a + m, hi * k], [lo * k, c - m]]


def continuum(v, end):
    for u in [ONE, -ONE]:
        for i, a in enumerate(matrices(v, end, u, True)):
            psd(a, ("point", u, i))
    count = 0
    zeros = 0
    for i, n in enumerate([2, 4, 2, 4, 2]):
        for j in range(1, n + 1):
            vals = []
            for k in range(j + 1):
                u = -1 + (end + 1) * k / j
                mat = list(matrices(v, end, u))[i]
                vals.append(leading(mat, j))
            coeffs = bernstein(vals)
            require(
                all(z.sign() >= 0 for z in coeffs) and coeffs[-1].sign() == 1,
                ("Bernstein", i, j, [z.sign() for z in coeffs]),
            )
            count += len(coeffs)
            zeros += sum(x == 0 for x in coeffs)
    require((count, zeros) == (43, 2), "Bernstein counts")
    return count


def verify(tables, end):
    require(len(tables) == 2, "two designations")
    for mode, table in enumerate(tables):
        name = ["B (same player)", "C (different players)"][mode]
        v = edge_data(table, mode)
        products(v, mode)
        budgets(v, mode)
        print(name, "all scalar inequalities passed")
        free_edge(v)
        first_layer(v)
        print(name, "operator coefficients passed")
        count = continuum(v, end)
        print(name, count, "Bernstein coefficients and both isolated signs passed")


def records(source):
    """Read only the integer rows in the five typeset tables."""
    import re

    tables = {key: {} for key in "ABC"}
    groups = []
    current = None
    for line in source.splitlines():
        if line.startswith("% group "):
            tag, size = line.split()[2:]
            groups.append(tag)
            current = tables[tag[0]]
            count, name = 0, ""
            continue
        if line.startswith(r"\prices{"):
            require(current is not None, "data outside table")
            args = re.findall(r"\{([^{}]*)\}", line)
            require(
                len(args) == 7
                and line == r"\prices" + "".join("{" + x + "}" for x in args),
                "price row",
            )
            if args[0]:
                name = args[0]
                require(name not in current, "duplicate array")
                current[name] = []
            row = [int(a) for a in args[1:] if a]
            current[name].extend(row)
            count += len(row)
            continue
        if line == "% finish":
            require(count == int(size), "coefficient count")
            current = None
    require(groups == ["A", "B1", "B2", "C1", "C2"] and current is None, "tables")
    return [unpack(tables[k], i) for i, k in enumerate("ABC")]


def unpack(prices, section):
    """Use zero-based row order and recover omitted matrix entries."""
    n = 4 if section == 0 else 8
    sigma = 1 if n == 4 else 3

    def data(key, *shape):
        numbers = iter(prices.pop(key))

        def rec(dims):
            if not dims:
                return next(numbers)
            return [rec(dims[1:]) for _ in range(dims[0])]

        ans = rec(shape)
        require(next(numbers, None) is None, ("too many entries", key))
        return ans

    def symmetric(key, m, block=0):
        a = [[None] * m for _ in range(m)]
        xs = iter(prices.pop(key))
        for i in range(m):
            start = i if block == 0 else (1 + i // block) * block
            for j in range(start, m):
                a[i][j] = a[j][i] = next(xs)
        require(next(xs, None) is None, ("too many entries", key))
        return a

    def opposite(a):
        return [[-a[i ^ sigma][j ^ sigma] for j in range(n)] for i in range(n)]

    e, f, y = data("E", 8, 2), data("F", 8, 2), data("Y", 4, 2)
    r, k, z = data("R", 16), data("K", 16), data("z", 8)
    c = [symmetric("C_0", n), symmetric("C_1", n)]
    c.extend([opposite(c[1]), opposite(c[0])])
    g = [symmetric("G_" + str(q), 2 * n, 2 if section else 0) for q in BITS]
    l = symmetric("L", n, 1 if section else 0)
    ans = {"unit": 10**10, "G": g, "L": l, "C": c}
    if section == 0:
        ans.update(E=e, F=f, Y=y, k=k, r=r, fill=z, P=data("P", 4), target=51972456800)
    else:
        for i in EIGHT:
            l[i][i] = z[i]
            a = 2 * i
            for q in BITS:
                m = g[q]
                m[a][a], m[a + 1][a + 1] = e[i][q], f[i][q]
                m[a][a + 1] = m[a + 1][a] = 10**10
        ks = [k, data("K_0", 16)] if section == 1 else [k]
        ans.update(
            e=e,
            f=f,
            y=y,
            K=ks,
            R=r,
            z0=z,
            z1=data("b", 2),
            extra=data("D", 5),
            M=data("M", 2, 2, 3),
            Q=data("Q", 2, 2),
        )
        ans.update({key: data(key, 8, 2) for key in ["H", "J", "T"]})
    require(not prices, "unused tables")
    return ans


def main():
    default = Path(__file__).resolve().parents[1] / "paper" / "readouts.tex"
    bound, same, different = records(
        (Path(sys.argv[1]) if len(sys.argv) > 1 else default).read_text()
    )
    a, b, c = integer_bound(bound)
    require((a, b, c) == (112, 51972456640, 51972456728), "set A maxima")
    require((4 * 10**10 + c) * 10**11 == 57482785455 * 16 * 10**10, "set A bound")
    print("A (commuting bits)", a, "positive leading minors")
    print("Maximal endpoint and rescaled mixed costs", b, c, "in units of 10^-10")
    print("Uniform upper bound 0.57482785455")
    verify([same, different], ONE / 8)


if __name__ == "__main__":
    main()
