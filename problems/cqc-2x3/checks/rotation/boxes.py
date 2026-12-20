"""Generate outward-rounded inputs for the angular comparison. All endpoints are integers."""

import math
from fractions import Fraction as F
from pathlib import Path

S = 1 << 156


def require(p, msg):
    if not p:
        raise ArithmeticError(msg)


def exact(a, b=None):
    z = object.__new__(I)
    z.lo = a
    z.hi = a if b is None else b
    require(type(a) == int and type(z.hi) == int and a <= z.hi, "interval")
    return z


def iv(q):
    return q if isinstance(q, I) else I(q)


class I:
    def __init__(self, v):
        a = F(v) * S
        self.lo = math.floor(a)
        self.hi = math.ceil(a)

    def __add__(self, b):
        b = iv(b)
        return exact(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return exact(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + -iv(b)

    def __rsub__(self, b):
        return iv(b) + -self

    def __mul__(self, b):
        b = iv(b)
        u = self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi
        return exact(min(u) // S, -((-max(u)) // S))

    __rmul__ = __mul__

    def rec(self):
        require(self.lo > 0, "reciprocal")
        return exact(S * S // self.hi, -((-S * S) // self.lo))

    def __truediv__(self, b):
        return self * iv(b).rec()

    def __rtruediv__(self, b):
        return iv(b) * self.rec()

    def sqrt(self):
        require(self.lo >= 0, "sqrt")
        return exact(math.isqrt(S * self.lo), math.isqrt(S * self.hi) + 1)

    def sq(self):
        a, b = self.lo, self.hi
        return exact(
            0 if a <= 0 <= b else min(a * a, b * b) // S, -((-max(a * a, b * b)) // S)
        )

    def abs(self):
        return exact(max(abs(self.lo), abs(self.hi)))

    def mark(self, n=51):
        t = 1 << n
        return (self.lo * t // S, -((-self.hi * t) // S))

    def loose(self, v):
        r = iv(v).hi
        return exact(self.lo - r, self.hi + r)

    def inside(self, a, b):
        return self.lo >= iv(a).hi and self.hi <= iv(b).lo


def series(x, kind="cos"):
    # Maclaurin sine or cosine through degree 127, exponential only on [-2,2].
    x = iv(x)
    n = 128
    expo = kind == "exp"
    require(x.abs().hi <= (2 if expo else 15) * S, "trigonometric range")
    y = I(0)
    v = I(1)
    for j in range(n):
        f = 1 if expo else (1, 0, -1, 0)[(j - (kind == "sin")) % 4]
        if f:
            y = y + v * f
        v = v * x / (j + 1)
    return y.loose(v.abs() * (8 if expo else 1))


def short_atan(x):
    # real x here is reciprocal of an integer >=5
    return I(sum((-1) ** i * x ** (2 * i + 1) / (2 * i + 1) for i in range(40))).loose(
        x**81 / 81
    )


pi = 16 * short_atan(F(1, 5)) - 4 * short_atan(F(1, 239))


def atanh(x):
    a = I(0)
    t = x
    for i in range(120):
        a += t / (2 * i + 1)
        t *= x * x
    return a.loose(t / ((2 * i + 1) * (1 - x * x)))


def cosh(x):
    a = series(x, "exp")
    return (a + 1 / a) / 2


def sinh(x):
    a = series(x, "exp")
    return (a - 1 / a) / 2


def span(a, b):
    return exact(iv(a).lo, iv(b).hi)


def mid(x):
    return exact((x.lo + x.hi) // 2)


def trig(x, kind="cos"):
    return series(mid(x), kind).loose((x - mid(x)).abs())


class Jet:
    """Value and first two derivatives in one coordinate, on an interval."""

    def __init__(self, u, v=0, w=0):
        self.u, self.v, self.w = iv(u), iv(v), iv(w)

    def __neg__(self):
        return Jet(-self.u, -self.v, -self.w)

    def __add__(self, a):
        b = jet(a)
        return Jet(self.u + b.u, self.v + b.v, self.w + b.w)

    __radd__ = __add__

    def __sub__(self, b):
        return self + -jet(b)

    def __rsub__(self, b):
        return jet(b) + -self

    def __mul__(self, a):
        b = jet(a)
        return Jet(
            self.u * b.u,
            self.v * b.u + self.u * b.v,
            self.w * b.u + 2 * self.v * b.v + self.u * b.w,
        )

    __rmul__ = __mul__

    def rec(self):
        b = self.u.rec()
        return Jet(b, -self.v * b * b, (2 * b * self.v.sq() - self.w) * b * b)

    def __truediv__(self, b):
        return self * jet(b).rec()

    def __rtruediv__(self, b):
        return self.rec() * b

    def sqrt(self):
        s = self.u.sqrt()
        v = self.v / (2 * s)
        return Jet(s, v, (self.w - 2 * v.sq()) / (2 * s))

    def angle_freq(self):
        t = 1 - self.u.sq()
        # real atanh on the Bloch length
        y = exact(atanh(exact(self.u.lo)).lo, atanh(exact(self.u.hi)).hi)
        return Jet(y, self.v / t, (self.w + 2 * self.u * self.v.sq() / t) / t) / 2


def jet(b):
    return b if isinstance(b, Jet) else Jet(b)


def phase(t, h, tail):
    if tail:
        c = s = span(-1, 1)
        v = h.v
        w = h.w * t
    else:
        c = trig(h.u * t)
        s = trig(h.u * t, "sin")
        v = h.v * t
        w = h.w * t
    return Jet(c, -s * v, -c * v.sq() - s * w), Jet(s, c * v, -s * v.sq() + c * w)


def fixed(x, z, y):
    r = (x * x + y * y + z * z).sqrt()
    a = (1 - x * x).sqrt()
    b = (1 - z * z).sqrt()
    l = (1 - r * r).sqrt()
    g = 1 - (x * x + y * y) / ((1 + l) * b * b)
    f = 1 - (z * z + y * y) / ((1 + l) * a * a)
    return a, b, l, g, f, x * z / (r * r), -y / r


def varying(x, z, c, s, p):
    a, b, l, g, f, r, d = p
    u = -r * c + d * s
    e = r * s + d * c
    k = ((l * (1 + l) / 2).sqrt() * u + l * l * r) / (a * b)
    v = (l * (1 - l) / 2).sqrt() * e / (a * b)
    m = ((2 * l).sqrt() * u + l * (2 - l) * (1 + l).sqrt() * r) / (a * b)
    j = -l * (x / a + z * m / (b * (1 + l).sqrt()))
    i = -l * (z / b + x * m / (a * (1 + l).sqrt()))
    return k, v, m, j, i


def curvature(bounds, radii, t, tail=False, rotated=True):
    # For tail t ranges over reciprocal frequencies in [0,1/10].
    # First and second derivatives are divided by real time and its square on the tail.
    e = [I(0) for _ in range(7)]
    for r0 in range(3):
        direction = ((1, 1, 0), (1, -1, 0), (0, 0, 1))[r0]
        x, z, y = [
            Jet(u, direction[i] if rotated else int(i == r0))
            for i, u in enumerate(bounds)
        ]
        r = (x * x + y * y + z * z).sqrt()
        h = r.angle_freq()
        c, s = phase(t, h, tail)
        if tail:
            x, z, y = (Jet(v.u, v.v * t, 0) for v in (x, z, y))
        p = fixed(x, z, y)
        a, b, l, g, f, *_ = p
        k, v, m, j, i = varying(x, z, c, s, p)
        q = m * m - l
        a2 = [
            g,
            a * k,
            a * v,
            x * g + a * j,
            x * x + a * a * f,
            2 * x * a * k + a * a * i,
            x * x * g + 2 * x * a * j + a * a * q,
        ]
        for ind, val in enumerate(a2):
            e[ind] += val.w.abs() * radii[r0].sq() / 2
    o = 2 * exact(max(e[1].hi, e[2].hi)) + e[3]
    return e[0] + o, e[4] + e[5] + e[6] + o


# Each column of errors is verified before generating a vertex input.
# Check both endpoint budgets on the entire interval. The convex
# combination then covers the interpolation error at every interior point.
def estimate(bounds, radii, fees, rotated):
    for j in range(25):
        t = span(F(10 * j, 24), F(10 * (j + 1), 24)) if j < 24 else span(0, F(1, 10))
        a, b = curvature(bounds, radii, t, j == 24, rotated)
        for c0, c1, d0, d1 in fees:
            if j == 24:
                c, d = I(F(c1, 10**6)), I(F(d1, 10**6))
            else:
                u = exact(t.sq().lo)
                c = (c0 + c1 * u) / 10**6
                d = (d0 + d1 * u) / 10**6
            require(a.hi < c.lo and b.hi < d.lo, ("interpolation", j, fees))


def seq(c, n):
    # (cos(kc),sin(kc)), k from 0 through n
    a, b = series(c), series(c, "sin")
    u, v = I(1), I(0)
    for k in range(n + 1):
        yield u, v
        u, v = u * a - v * b, u * b + v * a


def vertex(row, cost, ex):
    (x, z, y, ell, f0, th, th0, sh, rt, ww, rs, rt0, *zeta) = map(I, row["params"])
    gamma = zeta[7]
    pi2 = zeta[5]
    require(gamma.lo > 0 and 0 <= pi2.lo and pi2.hi <= S and zeta[8].lo > 0, "blend")
    defect0, growth0, defect1, growth1 = [I(F(t, 10**6)) for t in cost]

    def delta(t2):
        return defect0 + growth0 * t2, defect1 + growth1 * t2

    pq = fixed(x, z, y)
    a, b, l, g, f, R, D = pq
    p = x / a
    freq = atanh((x * x + z * z + y * y).sqrt()) / 2
    r = I(".9")
    Fc = r / sinh(r)
    require(
        all(t.inside(0, 1) for t in (th, th0, rt, ww, rt0))
        and (1 / (1 + rt / 3) - ww * (1 + Fc)).lo > 0,
        "weights",
    )
    require(ell.lo > 0 and f0.lo > 0 and (2 * th + sh).lo > 0, "scales")

    def weights(t2, tr):
        q = tr - Fc
        return (
            2 * th0 * (1 + rt0 * t2) / (1 + rt0 / 3),
            (2 * th + sh) * ((1 + rt * t2) / (1 + rt / 3) + ww * q),
            sh + rs * q,
        )

    require(g.inside(0, 1) and p.inside(0, 1) and a.sq().inside("1/2", 1), "prefactors")
    for t in [I("-19/32"), I("11/32")]:
        c = (1 - t * t) / (1 + t * t)
        s = 2 * t / (1 + t * t)
        require(((c * c - s * s) * b - 2 * c * s * z).hi < 0, "endpoint")
    A = 2 * (1 - th0) - ex
    B = 2 * (1 - th0) * p
    C = 2 * (1 - th) + 2 * (1 - th0) * p.sq() - ex
    target = [I(0) for _ in range(9)]
    limlo = []
    limhi = []
    for index, weight, L, Fx, Y in [
        (row["id1"], 1 - pi2, ell, f0, I(1)),
        (row["id2"], pi2, ell * zeta[8], zeta[6], gamma),
    ]:
        if weight.hi == 0:
            continue
        require(weight.lo > 0, "weight interval")
        beta, h0, b01, j1, e, gg, hh, e0, mu, sx, sy = map(I, params[index])
        require(Fx.lo > 0 and (Fx * a).hi < (I("3.8") * sx).lo, "X range")
        limlo.append((I("2.5") * sy / Y).lo)
        limhi.append((I("1.35") * sy / Y).lo)
        m = weight * (L / Fx).sq()
        u = weight * L.sq() / Fx
        w = weight * L.sq()
        A -= e0 * m
        B -= e0 * mu * u
        C -= (e + e0 * mu.sq()) * w
        for index, t in enumerate(
            [
                m * Y.sq(),
                2 * h0 * m * Y.sq(),
                (1 + beta) * u * Y,
                (1 - gg) * u * Y.sq(),
                2 * b01 * u * Y.sq(),
                w,
                2 * w * Y,
                (1 + hh) * w * Y.sq(),
                2 * j1 * w * Y.sq(),
            ]
        ):
            target[index] += t
    Ylo = exact(min(limlo))
    Yhi = exact(min(limhi))
    require(A.lo > 0 and (A * C - B.sq()).lo > 0, "skew")
    U = I("3/4")
    ch = span(1, cosh(freq * U))
    cw = span(1, cosh(r * U))
    sn = sinh(freq * U)
    v0, v1, tt = weights(I(1), I(0))
    v2, v3, _ = weights(I(0), I(0))
    require(min((v0 - v2).lo, (v1 - v3).lo) > 2 * (growth0 + growth1).hi, "tail slope")
    # uniform analytic strip via Hermitian part
    den = 16
    for j, ((c, s), (t, _)) in enumerate(
        zip(seq(freq / den, 10 * den), seq(r / den, 10 * den))
    ):
        if j % 2 == 0 and j != 10 * den:
            continue
        for sg in [-1, 1]:
            if j < 10 * den:
                e = I(F(1, den))
                u = (j * e).loose(e)
                c0 = c.loose(freq * e)
                s0 = s.loose(freq * e) * sg
                t2 = u.sq() - span(0, U.sq())
                tw = t.loose(r * e)
            else:
                c0 = s0 = tw = span(-1, 1)
                t2 = 100 - U.sq()
            k, v, m, j0, i = varying(x, z, c0 * ch, s0 * ch, pq)
            dm = (2 * l).sqrt() * (R * s0 + D * c0) * sn / (a * b)
            q = m.sq() - span(0, dm.sq().abs()) - l
            mu0, mu1, lam = weights(t2, tw * cw)
            diag = ((f + q).abs() + ((f - q).sq() + 4 * i.sq()).sqrt()) / 2
            off = (j0.abs() + (j0.sq() + 4 * k.sq() + 4 * v.sq()).sqrt()) / 2
            h0, h1 = delta(t2)
            m0 = I("1/12") + 2 * (h0 + h1)
            u = mu0 - m0
            w = 1 + mu1 + lam - diag - m0
            require(
                u.lo > 0 and w.lo > 0 and (u * w - off.sq()).lo > 0,
                ("strip", j, sg, u.lo / S, w.lo / S, off.hi / S),
            )
    c = exact(-ch.hi, ch.hi)
    k, v, m, j0, i = varying(x, z, c, c, pq)
    require(all(w.abs().hi < 5 * S for w in (k, v, m, j0, i, m.sq() + l)), "moduli")
    require((sh + rs.abs() * (cw + Fc)).hi < S, "shift modulus")
    yield [p, sh, *zeta[:5], ex, Ylo, Yhi, *target]
    E = series(pi / 7, "exp")
    P = I(1)
    for j, ((c, s), (w, _)) in enumerate(zip(seq(freq / 7, 84), seq(r / 7, 84))):
        t2 = I(F(j * j, 49))
        u, w0, lam = weights(t2, w)
        beta = pi / (P + 1 / P + 2)
        wt = beta / 7
        aa, bb = delta(t2)
        for sg in [1, -1] if j else [1]:
            k, v, m, j0, i = varying(x, z, c, s * sg, pq)
            q = m * m - l
            yield [wt, g, f, k, v, j0, i, q, lam, 1 / u, 1 / w0, aa, bb / (a * a)]
        P = P * E


params = {
    "a": [
        "1.375",
        "12.075",
        ".72",
        ".027",
        "9.93",
        ".024",
        ".004",
        "172",
        ".095",
        "1.2",
        "1.2",
    ],
    "b": [
        "1.352",
        "10.95",
        ".76",
        ".034",
        "9.2",
        ".032",
        ".005",
        "141",
        ".107",
        "1.1",
        "1.1",
    ],
    "c": [
        "1.309",
        "9.56",
        ".765",
        ".044",
        "8.28",
        ".04",
        ".006",
        "105",
        ".124",
        "1",
        "1",
    ],
}


def read(path):
    lines = Path(path).read_text().splitlines()
    for s in lines:
        if not s.strip() or s[0] == "#":
            continue
        code, *data = s.split()
        require(code in ("a", "b", "c", "ab", "bc") and len(data) == 21, "data")
        yield {
            "id1": code[-1],
            "id2": code[0],
            "params": [F(int(v), 10**8) for v in data],
        }


def emit(row, file, charge=(50, 12, 95, 41), spare="1/50000"):
    data = list(vertex(row, charge, I(spare)))
    require(len(data) == 170 and len(data[0]) == 19, "rows")
    Path(file).write_text(
        "".join(
            " ".join(str(a) for z in line for a in z.mark()) + "\n" for line in data
        )
    )
    print(file, "passed", flush=True)


# The first eight lines use the original independent x,z coordinates.
# The remaining lines use mean m=(x+z)/2 and difference r=(x-z)/2.
nodes = [
    400,
    402,
    404,
    408,
    412,
    415,
    418,
    421,
    424,
    427,
    429,
    431,
    433,
    435,
    439,
    443,
    447,
    451,
    455,
]


def fee(t):
    if t in (400, 402, 429, 431, 433):
        return (33, 7, 60, 29)
    if 415 <= t <= 424:
        return (55, 12, 106, 48)
    return (98, 20, 190, 82)


def checks():
    table = list(read("boxes.dat"))
    require(len(table) == 8 + 2 * len(nodes), "count")
    d = F(1, 400)
    y = F(1, 500)
    for i, (n, m, cost) in enumerate(
        [(449, 451, (13, 3, 27, 11)), (408, 411, (25, 6, 50, 21))]
    ):
        lo, hi = F(n, 1000), F(m, 1000)
        r = I((hi - lo) / 2)
        xy = span(lo, hi)
        estimate([xy, xy, span(-y, y)], [r, r, I(y)], [cost], False)
        print("square", n, m, "passed", flush=True)
        for j, (x, z) in enumerate(((lo, lo), (lo, hi), (hi, lo), (hi, hi)), i * 4):
            row = table[j]
            require(row["params"][:3] == [x, z, y], ("square", j))
            yield j, row, cost, "1/10000"
    for i, j in zip(nodes, nodes[1:]):
        lo, hi = F(i, 1000), F(j, 1000)
        estimate(
            [span(lo, hi + d), span(lo - d, hi), span(-y, y)],
            [I((hi - lo) / 2), I(d / 2), I(y)],
            [fee(i), fee(j)],
            True,
        )
        print("interval", i, j, "passed", flush=True)
    for i, n in enumerate(nodes):
        for k in (0, 1):
            j = 8 + 2 * i + k
            row = table[j]
            require(
                row["params"][:3] == [F(n, 1000) + k * d, F(n, 1000) - k * d, y],
                ("band", j),
            )
            yield j, row, fee(n), "1/50000"


if __name__ == "__main__":
    for j, row, cost, spare in checks():
        emit(row, "b" + str(j) + ".in", cost, spare)
