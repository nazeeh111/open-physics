"""Rational verification of the extremal constants and two support polynomials.

Decimal iteration gives proposal centers and matrices only. The proof uses
integers and rational intervals, without external modules or assert.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import prod

S = 10**60


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


class Box:
    """Closed interval with integer endpoints in units of 10^-60."""

    __slots__ = "lo", "hi"

    def __init__(self, a, b):
        require(a <= b, "empty box")
        self.lo, self.hi = a, b

    def __add__(self, y):
        y = point(y)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        y = point(y)
        a, b, c, d = self.lo, self.hi, y.lo, y.hi
        v = (a * c, a * d, b * c, b * d)
        return Box(min(v) // S, -((-max(v)) // S))

    __rmul__ = __mul__

    def inv(self):
        require(self.lo * self.hi > 0, "zero divisor")
        return Box(S**2 // self.hi, -((-(S**2)) // self.lo))

    def __truediv__(self, y):
        return self * point(y).inv()

    def __rtruediv__(self, y):
        return self.inv() * y

    def __pow__(self, j):
        require(type(j) is int and j >= 0, "integer power")
        return prod([self] * j, start=point(1))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))

    def mid(self):
        return D(self.lo + self.hi) / D(2 * S)

    def inside(self, a, b):
        return point(a).hi < self.lo <= self.hi < point(b).lo

    def __repr__(self):
        def show(n):
            a, b = divmod(abs(n), 10**14)
            return ("-" if n < 0 else "") + f"{a}.{b:014d}"

        d = S // 10**14
        return "[" + show(self.lo // d) + ", " + show(-((-self.hi) // d)) + "]"


def point(x):
    if isinstance(x, Box):
        return x
    require(type(x) in (int, str, Q, D), "exact input")
    x = Q(x) * S
    return Box(x // 1, -((-x) // 1))


def span(a, b):
    return Box(point(a).lo, point(b).hi)


def root2(x):
    from math import isqrt

    x = point(x)
    require(x.lo > 0, "square root")
    return Box(isqrt(x.lo * S), isqrt(x.hi * S) + 1)


def root3(x):
    x = point(x)
    require(x.lo > 0, "cube root")

    def lower(N):
        a, b = 0, S
        while b**3 <= N:
            b *= 2
        while a + 1 < b:
            m = (a + b) // 2
            if m**3 <= N:
                a = m
            else:
                b = m
        return a

    return Box(lower(x.lo * S**2), lower(x.hi * S**2) + 1)


def constants(m):
    def test(n):
        r = Q(n, S)
        n = m + 1
        return m**m * (1 - r**n) ** n - n**n * r**m * (1 + r) * (1 + r**m) ** m

    left, right = 0, S
    while left + 1 < right:
        j = (left + right) // 2
        if test(j) > 0:
            left = j
        else:
            right = j
    require(test(left) > 0 > test(right), "root bracket")
    r = Box(left, right)
    s = r**m
    a, b = (1 - r) / (1 + r), (1 - s) / (1 + s)
    u = (r / (1 + r) + m / (1 + s)) / (m + 1)
    v = 1 - u
    al = r * v / (u - r * v)
    be = s * u / (v - s * u)
    z = (1 + a) ** m * (1 - b) / (a + b)
    L = root3(z) if m == 3 else root2(z)
    U = 2 * L / (1 - a * a)
    kap = L / (a + b)
    V = a * U * U / 2
    c0 = (m - 1) * al * (1 + al) * U * U / (2 * m * (1 + al + be))
    cs = m * V - U * kap
    cD = U * L / 2
    fee = (cs + m * c0) / cD
    return dict(
        r=r,
        a=a,
        b=b,
        u=u,
        C=1 / (r ** (m - 1)),
        al=al,
        be=be,
        L=L,
        U=U,
        V=V,
        kap=kap,
        c0=c0,
        cs=cs,
        cD=cD,
        fee=fee,
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def values(t):
    """Chebyshev polynomials and first two derivatives."""
    z = t * 0
    a, d, e = [1 + z, t], [z, z + 1], [z, z]
    for j in range(2, 9):
        e.append(4 * d[-1] + 2 * t * e[-1] - e[-2])
        d.append(2 * a[-1] + 2 * t * d[-1] - d[-2])
        a.append(2 * t * a[-1] - a[-2])
    return a, d, e


def system(m, outer, v, k):
    x, b, fee = -k["a"], k["b"], k["fee"]
    c = v[:9]
    nodes = [0 * x - 1] + v[9:] + [0 * x + 1]
    res, J = [], []

    def add(f, coef, i=None, der=0):
        row = coef + [x * 0] * (len(nodes) - 2)
        if i is not None and 0 < i < len(nodes) - 1:
            row[8 + i] = der
        res.append(f)
        J.append(row)

    for i, t in enumerate(nodes):
        a, d, e = values(t)
        y = dot(c, d)
        add(
            dot(c, a)
            - (1 if outer and i == len(nodes) - 1 else (-1) ** (i + int(outer and m == 3))),
            a,
            i,
            y,
        )
        if 0 < i < len(nodes) - 1:
            add(y, d, i, dot(c, e))
    if outer:
        for t in (x, b):
            a = values(t)[0]
            add(dot(c, a), a)
        if m == 2:
            add(c[8], [(x * 0) if i != 8 else (x * 0) + 1 for i in range(9)])
    else:
        add(sum(1 / (x - z) for z in nodes) - fee, [x * 0] * 9)
        J[-1][9:] = [1 / (x - z) ** 2 for z in nodes[1:-1]]
    require(len(res) == len(v), "equation count")
    return res, J


def invert(A):
    """Untrusted preconditioner by pivoted dense elimination."""
    n = len(A)
    B = [v + [D(int(i == j)) for j in range(n)] for i, v in enumerate(A)]
    for i in range(n):
        j = max(range(i, n), key=lambda j: abs(B[j][i]))
        B[i], B[j] = B[j], B[i]
        q = B[i][i]
        B[i] = [y / q for y in B[i]]
        for j in range(n):
            if j != i:
                r = B[j][i]
                B[j] = [x - r * y for x, y in zip(B[j], B[i])]
    return [row[n:] for row in B]


def guess(m, outer, k):
    if m == 2 and outer:
        c = "0.13 0.135 0.215 -0.08 0.18 -0.55 0.48 0.5 0"
        nodes = "-0.748 -0.308 0.185 0.635"
    elif m == 2:
        c = "-0.038 -0.082 -0.099 -0.13 -0.18 -0.25 -0.37 -0.53 0.68"
        nodes = "-0.92 -0.69 -0.35 0.049 0.45 0.79"
    elif outer:
        c = "0.13 0.24 0.18 0.075 -0.05 -0.17 -0.18 0.85 -0.085"
        nodes = "-0.903 -0.63 -0.228 0.23 0.664"
    else:
        c = "0 0 0 0 0.001 -0.011 0.10 -0.989 -0.104"
        nodes = "-0.895 -0.604 -0.194 0.25 0.64 0.906"
    v = list(map(D, (c + " " + nodes).split()))
    params = {i: j.mid() for i, j in k.items()}
    for _ in range(8):
        r, J = system(m, outer, v, params)
        B = invert(J)
        v = [a - dot(b, r) for a, b in zip(v, B)]
    return v, B


def certify_box(m, outer, k, digits=24):
    require(digits in (24, 41), "test radius")
    v, B = guess(m, outer, k)
    v = [point(x.quantize(D("1e-43"))) for x in v]
    require(all(x.lo == x.hi for x in v), "exact decimal center")
    B = [[point(x) for x in row] for row in B]
    rad = S // 10**digits
    I = [Box(x.lo - rad, x.hi + rad) for x in v]
    r, _ = system(m, outer, v, k)
    _, J = system(m, outer, I, k)
    for i, row in enumerate(B):
        require(4 * dot(row, r).mag() < rad, "Newton residual")
        total = sum((dot(row, col) - int(i == j)).mag() for j, col in enumerate(zip(*J)))
        require(4 * total < S, "Jacobian error")
    # The map y -> y - B F(y) contracts on I, and B is invertible.
    return I


def support(m, outer, k):
    I = certify_box(m, outer, k)
    c = I[:9]
    nodes = [point(-1)] + I[9:] + [point(1)]
    sign = [(-1) ** (j + int(outer and m == 3)) for j in range(len(nodes))]
    if outer:
        sign[-1] = 1

    def at(t, j):
        return dot(c, values(point(t))[j])

    for i, t in enumerate(nodes):
        if i:
            require(nodes[i - 1].hi < t.lo, "point order")
        if i == 0:
            require((at(t, 1) * sign[i]).hi < 0, "start derivative")
        elif i == len(nodes) - 1:
            require((at(t, 1) * sign[i]).lo > 0, "end derivative")
        else:
            require((at(t, 2) * sign[i]).hi < 0, "simple extremum")
    if outer:
        left, right = (".90752", ".90754") if m == 3 else (".90176", ".90178")
        extra = span(left, right)
        require(nodes[-2].hi < extra.lo < extra.hi < S, "extra critical point location")
        require(at(left, 1).hi < 0 < at(right, 1).lo, "bracket extra point")
        require(at(extra, 0).inside("-0.4", "0.1"), "extra value")
    # Six crossings for degree eight, five for degree seven. With
    # these endpoint signs there can be no further critical point.
    x = -k["a"]
    b = k["b"]
    sites = nodes + ([b] if outer else []) + [x]
    last = 7 if outer and m == 2 else 8
    require(len(sites) == last + 1, "degree")

    def deriv(i, j):
        if i == j:
            return sum(1 / (sites[i] - v) for l, v in enumerate(sites) if l != i)
        return prod(
            (1 if i == l else sites[i] - v) / (sites[j] - v)
            for l, v in enumerate(sites)
            if l != j
        )

    weights = [deriv(last, j) * sg * (1 if outer else -1) for j, sg in enumerate(sign)]
    require(all(l.lo > 0 for l in weights), "support signs")
    s, d = at(x, 0), at(x, 1)
    print("outer" if outer else "middle", nodes)
    print("coefficients", c)
    print("support", weights, "s", s, "d", d)
    if outer:
        require(deriv(last, last - 1).hi < 0, "boundary multiplier")
        if m == 3:
            require(deriv(8, 8).inside(".70", ".71"), "support slope")
            require(d.inside("7.75", "7.76"), "outer derivative")
        else:
            require(deriv(7, 7).inside("-.90", "-.89"), "support slope")
            require(prod(x - t for t in sites[:-1]).hi < 0, "leading term")
            require(d.inside("7.07", "7.08"), "outer derivative")
    else:
        require(at(b, 0).lo > 0, "positive at b")
        if m == 3:
            require(s.inside(".246", ".247") and d.inside("-7.49", "-7.46"), "middle range")
        else:
            require(c[-1].lo > 0, "leading sign")
            require(s.inside(".062", ".064") and d.inside("-9.22", "-9.19"), "middle range")
        j = 2
        require(
            deriv(j, 8).mag() > 0 and (deriv(j, 8).lo > 8 * S or deriv(j, 8).hi < -8 * S),
            "central derivative",
        )
        require(
            max((deriv(j, i) / l).mag() for i, l in enumerate(weights)) < 3 * S, "node slopes"
        )
        require((128 / ((1 - nodes[j] ** 2) * weights[j])).hi < 49 * S, "curvature")
    return s, d


def compute(m):
    k = constants(m)
    for i, v in k.items():
        print(i, v)
    with localcontext() as ctx:
        ctx.prec = 48
        _, d0 = support(m, True, k)
        s, d = support(m, False, k)
    c0, cs, cD, fee = (k[n] for n in ("c0", "cs", "cD", "fee"))
    if m == 3:
        x = root3(cD * (fee * s - d + d0) / (12 * c0))
        p = x + s / (2 * x * x)
        q = 3 * x
        J = c0 * (q - p)
        chi = 6 * c0 * x
        require(
            c0.inside(".0819", ".082")
            and cs.inside(".872", ".873")
            and cD.inside(".490", ".491"),
            "cost constants",
        )
        require(
            x.inside("1.989", "1.991")
            and p.inside("2.02", "2.03")
            and q.inside("5.96", "5.98")
            and J.inside(".323", ".324"),
            "optimum",
        )
        require(chi.inside(".97796613320", ".97796613321"), "narrow result")
        print("q", q)
    else:
        x = root2(cD * (fee * s - d + d0) / (2 * c0))
        p = x + s / x
        J = c0 * (2 * x - p)
        chi = 2 * c0 * x
        require(
            c0.inside(".072", ".073")
            and cs.inside(".637", ".639")
            and cD.inside(".397", ".398"),
            "cost constants",
        )
        require(
            x.inside("6.72", "6.73") and p.inside("6.73", "6.74") and J.inside(".48", ".49"),
            "optimum",
        )
        require(chi.inside(".96964573546", ".96964573547"), "narrow result")
    print("X", x, "p", p, "J", J, "chi", chi)
    print("Fixed leading term", k["U"] * root2(3 if m == 3 else 2) / 2)


if __name__ == "__main__":
    for m in (2, 3):
        print("m =", m)
        compute(m)
    print("Support polynomials and both redesign coefficients verified.")
