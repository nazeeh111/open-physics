"""Check the two dimension-independent trace estimates using rational arithmetic.

Each row gives the ends of the z interval and the corresponding
values of h and m. The functions can jump between rows. All constants
are exact, including the terminating decimals below.
"""

from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parameters import require


EXACT = """
0    .1   .775 .58  .95 .62
.1   .2   .58  .47  .54 .41
.2   .4   .47  .33  .41 .32
.4   1    .33  .20  .31 .22
"""

ROBUST = """
0    .125 .75  .57  .95 .55
.125 .25  .57  .48  .52 .395
.25  .5   .48  .36  .39 .31
.5   1    .36  .25  .31 .23
"""


class Poly:
    """Bivariate polynomial in power coordinates."""

    def __init__(self, terms):
        self.terms = {k: Q(v) for k, v in terms.items() if v}

    @classmethod
    def of(cls, x):
        return x if isinstance(x, cls) else cls({(0, 0): x})

    def __add__(self, other):
        t = self.terms.copy()
        for key, b in self.of(other).terms.items():
            t[key] = t.get(key, 0)+b
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        t = {}
        b = self.of(other)
        for (i, j), x in self.terms.items():
            for (k, l), y in b.terms.items():
                key = i+k, j+l
                t[key] = t.get(key, 0)+x*y
        return Poly(t)

    __rmul__ = __mul__

    def __truediv__(self, number):
        return self*(Q(1)/number)

    def bernstein(self):
        """Convert to tensor Bernstein coefficients at the actual bidegree."""
        if not self.terms:
            return [[Q(0)]]
        n, m = (max(t) for t in zip(*self.terms))
        a = [[Q(0)]*(m+1) for _ in range(n+1)]
        # First convert one variable, then the other.
        for (i, j), x in self.terms.items():
            for k in range(i, n+1):
                a[k][j] += x*Q(comb(k, i), comb(n, i))
        b = [[Q(0)]*(m+1) for _ in range(n+1)]
        for k, row in enumerate(a):
            for j, x in enumerate(row):
                for l in range(j, m+1):
                    b[k][l] += x*Q(comb(l, j), comb(m, j))
        return b


def split_line(values):
    a, b = [], []
    while values:
        a.append(values[0])
        b.append(values[-1])
        values = [(x+y)/2 for x, y in zip(values, values[1:])]
    return a, b[::-1]


def check(coeffs, depth=0):
    """Return the leaf count and greatest depth in the sign proof."""
    if all(min(row) >= 0 for row in coeffs):
        return 1, depth
    require(depth < 2, "subdivision limit")
    require(all(coeffs[i][j] >= 0 for i in (0, -1) for j in (0, -1)),
            "negative value at a corner")
    leaves, height = 0, 0
    for part in zip(*(split_line(row) for row in coeffs)):
        for cell in zip(*(split_line(col) for col in zip(*part))):
            count, level = check(list(zip(*cell)), depth+1)
            leaves += count
            height = max(height, level)
    return leaves, height


def polynomials(y, z, h, m, v, q, w, high):
    x, a = y*y, 1+v*z
    l = 1-z*h*h/w
    b = a*(l-m*z-q)-Q(".61517")
    r = (1-x)*(l-2*h)+(1-z)*m
    if high:
        gain = (1-y)*(2*Q(".95305")-(Q(".64548")-q)*(1+y))
        g = a*gain-(1-z)*(a*q+Q(".61517"))
    else:
        g = (1+v)*Q(".61516")*z+a*(q*z-(Q(".762")+q)*x)
    g += a*(1-z)*(l*x-m*z)
    return b, r, g, g*r-a*(1-z)*(l-h)*(l-h)*x*(1-x)


def certify(v, q, w, rows):
    u = Poly({(1, 0): 1})
    t = Poly({(0, 1): 1})
    cut = Q(".678")
    prev, tests, leaves, depth = 0, 0, 0, 0
    for line in rows.strip().splitlines():
        lo, hi, h0, h1, m0, m1 = map(Q, line.split())
        require(prev == lo < hi <= 1, "gap in coverage")
        prev = hi
        regions = [(cut*u, lo+(hi-lo)*t, False)]
        if hi == 1:
            # Two triangles at the common zero of g and r.
            regions.extend([(1-(1-cut)*u, 1-(1-lo)*u*t, True),
                            (1-(1-cut)*u*t, 1-(1-lo)*u, True)])
        else:
            regions.append((cut+(1-cut)*u, lo+(hi-lo)*t, True))
        for y, z, high in regions:
            p = (z-lo)/(hi-lo)
            h, m = h0+(h1-h0)*p, m0+(m1-m0)*p
            for index, poly in enumerate(polynomials(y, z, h, m, v, q, w, high)):
                try:
                    n, level = check(poly.bernstein())
                except ArithmeticError as exc:
                    raise ArithmeticError((line, high, index, str(exc))) from exc
                tests += 1
                leaves += n
                depth = max(depth, level)
    require(prev == 1, "incomplete z range")
    return tests, leaves, depth


def verify(exact=EXACT, robust=ROBUST):
    s0, s1 = Q("5.19704249"), Q("5.19704250")
    def poly(s):
        return s**3-2*s**2-17*s+2
    require(poly(s0) < 0 < poly(s1), "cubic")
    vl, vh = s0/2-1, s1/2-1
    gl, gh = 4/(s1-1), 4/(s0-1)
    ul, uh = vl-gh, vh-gl
    require(ul > 0 and gl > Q(".95305") and uh < Q(".64548"), "high branch")
    require(gh**2/ul-ul < Q(".762") and uh/gl < Q(".678"), "cut point")
    require(Q(".61516") < vl/(1+vl) < vh/(1+vh) < Q(".61517"), "endpoint")
    reports = []
    for v, q, w, rows in [(Q("1.58"), Q(1, 16), Q(".1535"), exact),
                          (Q("1.2"), Q(1, 32), Q(".197"), robust)]:
        b = 1/gh-1/(2*(vl-q))
        require(b > 0 and vl-1/b > w+q, "transfer budget")
        reports.append(certify(v, q, w, rows))
    v, q = Q("1.2"), Q(1, 32)
    n0, n1 = (1+v)*vl/(1+vl), (1+v)*vh/(1+vh)
    require(vh+v < Q("2.8") and n1+q < Q("1.4"), "derivative")
    require((n1+q)**2 < Q("7.9")*(vl-n1), "error ratio")
    require(n0*(2*v-Q("1.4")) > Q("1.4")*q*(1+v)**2, "linear majorant")
    require(Q("9.3")+1+2*vh+2 < Q("15.5"), "two orders")
    require(max(s1/2+2, 2+8*gh-s0/2) < Q("7.5"), "spectral norm")
    require(2*(Q("15.5")+Q("7.5")) == 46, "combined loss")
    return reports


if __name__ == "__main__":
    for name, (tests, leaves, depth) in zip(("Exact", "Approximate"), verify(), strict=True):
        print(name, "polynomials", tests, "boxes", leaves, "maximum depth", depth)
    print("Verified both trace comparisons.")
