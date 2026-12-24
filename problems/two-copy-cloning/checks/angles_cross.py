"""Independent calculations with the prices returned by the two verifiers.

Use Python 3.11 or later. Requires angles.py and angles_designated.py.
No solver or external data are used.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import angles as arc
import angles_designated as flagged

bits = (0, 1)
cells = list(product(bits, repeat=2))
four = list(product(bits, repeat=4))


def g(x):
    return x**3 - 17*x**2 - 4*x + 4


# Work instead with t=2/s. The polynomial decreases on [0,1].
lo, hi = F(0), F(1)
for _ in range(120):
    u = (lo+hi)/2
    if g(u) > 0:
        lo = u
    else:
        hi = u
assert g(lo) > 0 > g(hi) and F(1, 3) < lo < hi < F(2, 5)


class Number:
    def __init__(self, a=0, b=0, c=0):
        self.v = (a, b, c)

    def __add__(self, v):
        return Number(*(a+b for a, b in zip(self.v, field(v).v)))

    __radd__ = __add__

    def __neg__(self):
        return Number(*(-a for a in self.v))

    def __sub__(self, v):
        return self+(-v)

    def __rsub__(self, v):
        return -self+v

    def __mul__(self, v):
        a, b, c = self.v
        d, e, f = field(v).v
        four = c*f
        three = b*f+c*e+17*four
        return Number(a*d-4*three, a*e+b*d-4*four+4*three, a*f+b*e+c*d+4*four+17*three)

    __rmul__ = __mul__

    def sign(self):
        if self.v == (0, 0, 0):
            return 0
        a, b, c = self.v
        u, v = a+b*lo+c*lo*lo, a+b*hi+c*hi*hi
        m = a+b*(lo+hi)/2+c*lo*hi
        assert min(u, v, m) > 0 or max(u, v, m) < 0, self.v
        return 1 if u > 0 else -1


def field(a):
    return a if isinstance(a, Number) else Number(a)


s = Number(2, F(17, 2), F(-1, 2))
t = Number(0, 1)
w = (s-t-1)*F(1, 4)
eta = F(1, 50000)
assert (s*t-2).sign() == (w*(s-1)-4).sign() == 0


def convert(price):
    a, b, c = price.c
    return a+b*s+c*s*s


def index(*v):
    return sum(a << i for i, a in enumerate(reversed(v)))


def data(mode):
    if mode == 0:
        raw = dict(e=arc.E, eb=arc.E, f=arc.F, fb=arc.F, K=arc.K, K0=arc.K,
                   R=arc.R, z=[arc.z], z1=[arc.z], y=arc.Y, P=arc.p)
    else:
        raw = flagged.prices(mode == 2)
    return {k: list(map(convert, v)) for k, v in raw.items()}


def pair(u, v):
    a = u.sign()
    assert a == 1 and (u*v-1).sign() >= 0


def edge(mode, d):
    for a, c, b, f in four:
        i = index(a, c, b, f)
        if mode == 2:
            pair(d["K"][i], d["K"][index(b, f, a, c)])
            pair(d["R"][i], d["R"][index(f, b, c, a)])
        else:
            pair(d["K"][i], d["K0"][index(f, b, c, a)])
            pair(d["R"][i], d["R"][index(c, a, f, b)])
        # Check the two diagonal parts using the trace and determinant.
        def psd(x, y, z):
            assert (x+z).sign() >= 0 and (x*z-y*y).sign() >= 0

        if not mode:
            q, v, z = map(convert, arc.L[c, b])
            psd(d["e"][i]-q, 1-v, d["f"][i]-z)
            u = (-1)**c
            psd(q+u*d["y"][b]-eta*w*w, v-eta*w, z-u*d["z"][0]-eta)
            continue
        lam = d["lam"][b]
        q = lam*w-(-1)**b*d["y"][b]
        z = lam*(s-1)*F(1, 4)-(-1)**b*d["z0"][0]
        psd(d["e"][i]-q, 1-lam, d["f"][i]-z)
        for sign in (-1, 1):
            psd(q+sign*d["y"][b]-eta*w*w, lam-eta*w, z+sign*d["z0"][0]-eta)
            assert (d["z"][0]+sign*d["z0"][0]).sign() >= 0
        j = index(a, c, b)
        q, v, z = d["mat"][3*j:3*j+3]
        psd(d["eb"][i]-q, 1-v, d["fb"][i]-z)
        for k in bits:
            h = (-1)**c*d["odd"][2*a+k]
            assert (d["z1"][0]+h).sign() >= 0
            psd(q+d["y0"][2*j+k]-eta*w*w, v-eta*w, z+h-eta)


def polynomial(d):
    # Eliminate the endpoint half first, leaving a two-dimensional Schur
    # complement. Check all numerator polynomials by local Taylor bounds.
    def add(a, b):
        return [(a[j] if j < len(a) else 0)+(b[j] if j < len(b) else 0)
                for j in range(max(len(a), len(b)))]

    def mult(a, b):
        u = [Number()]*(len(a)+len(b)-1)
        for j, v in enumerate(a):
            for i, r in enumerate(b):
                u[j+i] += v*r
        return u

    def sub(a, b):
        return add(a, [-v for v in b])

    counts = 0

    def positive(a, x=F(-1), y=F(-3, 4), depth=0):
        nonlocal counts
        b = [Number()]
        for v in a[::-1]:
            b = add([v], mult(b, [(x+y)/2, (y-x)/2]))
        lower = b[0] - sum(v.sign()*v for v in b[1:])
        if lower.sign() > 0:
            counts += 1
            return
        assert depth < 15
        positive(a, x, (x+y)/2, depth+1)
        positive(a, (x+y)/2, y, depth+1)

    a = [F(-175129, 10**6), F(-88434, 10**6)]
    b, m = F(-93836, 10**6), [1, 0, -1]
    positive(sub([d["z"][0]*d["z"][0]], add(mult(a, a), mult(m, [b*b]))))
    for v in bits:
        u, p, h = map(convert, arc.L[0, v])
        j, q, k = map(convert, arc.L[1, v])
        y = d["y"][v]
        p, q = p-eta*w, q-eta*w
        r, l = add([h-eta], a), sub([k-eta], a)
        det = sub(mult(r, l), mult(m, [b*b]))
        top = sub(mult([u-eta*w*w, y], det), mult([p*p], l))
        bot = sub(mult([j-eta*w*w, -y], det), mult([q*q], r))
        off = add(mult([y], det), [b*p*q])
        for poly in (r, det, top, sub(mult(top, bot), mult(m, mult(off, off)))):
            positive(poly)
    print("Complementary Schur test, Taylor intervals", counts)


def orient(mode, f, row, x, y, a, c, b, d):
    # f=0 for p, 1 for q. Free side has the first coordinate after orienting.
    if f and mode == 2:
        x, y, a, c, b, d = y, x, b, d, a, c
    elif f:
        row, x, y, a, c, b, d = row[::-1], x[::-1], y[::-1], c, a, d, b
    i, j = row
    return (x[0]^i, x[1]^j, y[1]^j, y[0]^i, c^j, b^i, a == i, d == j)


def endpoint(mode, prices):
    count = ties = 0
    for alice, z, (l, m) in product(bits, cells, cells):
        use = []
        for r in cells:
            row = []
            for h, k in cells:
                charge = Number()
                if alice:
                    x, y, a, c, b, d = z, r, l, m, h, k
                else:
                    x, y, a, c, b, d = r, z, h, k, l, m
                if x == y:
                    i, j = r
                    if alice:
                        charge += prices["K"][index(a^i, c^j, b^i, d^j)]
                    elif mode == 2:
                        charge += prices["K"][index(b^i, d^j, a^i, c^j)]
                    else:
                        charge += prices["K0"][index(d^j, b^i, c^j, a^i)]
                for f in bits:
                    u, v, w0, t0, g0, g1, ia, jd = orient(mode, f, r, x, y, a, c, b, d)
                    if alice ^ (f and mode == 2):
                        if ia:
                            charge += prices["f"][index(u, v, g1, g0)] if jd else prices["z"][0]
                    elif jd:
                        charge += prices["fb"][index(w0, t0, g0, g1)] if ia else prices["z1"][0]
                row.append(charge)
            use.append(row)
        # Move to the maximum in each row. For a tie the next distinct value
        # in any one row suffices for the margin to all losing assignments.
        maxima = []
        for row in use:
            high = row[0]
            for v in row[1:]:
                if (v-high).sign() > 0:
                    high = v
            maxima.append(high)
        gap = s-sum(maxima)
        count += 4**4
        if (l, m) != z:
            assert (gap-eta).sign() >= 0, (mode, alice, z, l, m)
            continue
        assert gap.sign() == 0
        tight = 1
        for r, row, high in zip(cells, use, maxima):
            n = 0
            for outcome, value in zip(cells, row):
                win = (high-value).sign() == 0
                expected = (outcome == z if r == z else True if r == (1-z[0], 1-z[1])
                            else outcome == (1-z[0], 1-z[1]))
                assert win == expected
                if not win:
                    assert (high-value-eta).sign() >= 0
                n += win
            tight *= n
        ties += tight
    assert count == 8192 and ties == 32
    print("Absolute endpoint assignments", count, "ties", ties)


def potentials(mode, prices, A, C, B, D, U, V, k):
    if mode:
        left = prices["P"][index(A, C^U, k, D if C == 0 else D^k)]
        right = prices["Q"][index(B, D^V)]+prices["n0"][index(B, k)]
    else:
        left, right = (prices["P"][index(a, b)] for a, b in ((A, C^U), (B, D^V)))
    return (-1)**C*left, (-1)**D*right


def mixed(mode, data):
    for f, r in product(bits, cells):
        ties = 0
        for x, y, (left, right), k in product(cells, cells, cells, bits if mode else (0,)):
            i, j = r
            out = (left, j, i, right) if f else (i, left, right, j)
            A, C, B, D, U, V, ia, jd = orient(mode, f, r, x, y, *out)
            assert ia and jd
            gap = s*F(1, 4)+sum(potentials(mode, data, A, C, B, D, U, V, k))
            if B == D == 0:
                gap -= data["e"][index(A, C, V, U)]
            if B == 0 and D:
                gap -= (-1)**C*data["y"][V^1]
            if A == C == 0:
                gap -= data["eb"][index(B, D, U, V)]
                if mode:
                    gap -= data["y0"][index(B, D, U, k)]
            if not mode and A == 0 and C:
                gap -= (-1)**D*data["y"][U^1]
            if U == V == 0:
                gap -= data["R"][index(A, C, B, D)]
            # Reconstruct the tie labels in physical player order.
            ax, bx = (x[::-1], y[::-1]) if f else (x, y)
            u, v = r[::-1] if f else r
            a = index(ax[0]^u, ax[1]^v, left^v)
            b = index(bx[1]^v, bx[0]^u, right^u)
            tie = ((a, b) in ((0, 0), (2, 2), (1, 3), (3, 1), (4, 4), (7, 7))
                   and (not mode or k == (a >= 4)))
            assert (gap.sign() == 0 if tie else (gap-eta).sign() >= 0), (f, r, x, y, out, k)
            ties += tie
        assert ties == 6

    # Cancellation with arbitrary values prior to subtraction of i or j.
    for i, (c0, c1), (d0, d1), a, b in product(bits, cells, cells, range(8), range(4)):
        k = d0^d1
        cur = (c0, c1)[i]
        assert sum(potentials(mode, data, a//4, cur^j, 0, dj^i, (a&1)^j, 0, k)[0]
                   for j, dj in enumerate((d0, d1))).sign() == 0
        assert sum(potentials(mode, data, 0, 0, b//2, d0^h, 0, (b&1)^h, k)[1]
                   for h in bits).sign() == 0
    print("Both mixed questions, all four physical rows and potential cancellations")


def main():
    for mode, label in enumerate(("arc", "same side", "different sides")):
        print(label)
        d = data(mode)
        edge(mode, d)
        if not mode:
            polynomial(d)
        endpoint(mode, d)
        mixed(mode, d)
        d["R"][5] -= F(1, 1000000)
        try:
            edge(mode, d)
        except AssertionError:
            continue
        raise AssertionError("Accepted a lowered reciprocal")


if __name__ == "__main__":
    main()
