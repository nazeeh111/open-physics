"""Two sharp constants in projection inequalities for positive contractions.

Python 3.10+, standard library only. Run with python3 -IB effects.py.
The proof explains the analytically zero coefficients removed at contacts.
"""
from fractions import Fraction
from math import comb, factorial, isqrt
from itertools import product


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


U = 10**50


class I:
    """Enclosures [a/U,b/U], outward rounding in every operation."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        require(type(a) is int and type(b) is int and a <= b, "endpoints")
        self.a, self.b = a, b

    def __add__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        o = rat(other)
        return I(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Poly):
            return NotImplemented
        o = rat(other)
        v = self.a*o.a, self.a*o.b, self.b*o.a, self.b*o.b
        return I(min(v)//U, -((-max(v))//U))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = rat(other)
        require(o.a > 0, "positive divisor")
        return self*I(U*U//o.b, -((-U*U)//o.a))

    def __rtruediv__(self, other):
        return rat(other)/self

    def root(self):
        require(self.a >= 0, "nonnegative root argument")
        return I(isqrt(self.a*U), 1+isqrt(self.b*U))

    def mag(self):
        return max(-self.a, self.b)

    def has_zero(self):
        return self.a <= 0 <= self.b

    def __repr__(self):
        return f"[{self.a}/{U},{self.b}/{U}]"


def rat(x):
    if isinstance(x, I):
        return x
    if type(x) is int:
        return I(U*x, U*x)
    require(type(x) is str, "exact literal")
    y = Fraction(x)*U
    require(y.denominator == 1, "representable literal")
    return I(y.numerator, y.numerator)


def around(c, radius):
    y = rat(c)
    require(y.a == y.b, "box center")
    return I(y.a-radius.a, y.a+radius.a)


class Poly:
    """Power coefficients in two variables, all enclosed by I."""
    def __init__(self, terms):
        self.terms = {k: rat(v) for k, v in terms.items() if rat(v).mag()}

    @staticmethod
    def of(v):
        return v if isinstance(v, Poly) else Poly({(0, 0): v})

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __add__(self, other):
        b = self.terms.copy()
        for k, v in self.of(other).terms.items():
            b[k] = b.get(k, 0)+v
        return Poly(b)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        b = {}
        o = self.of(other).terms
        for (i, j), v in self.terms.items():
            for (k, l), t in o.items():
                u = (i+k, j+l)
                b[u] = b.get(u, 0)+v*t
        return Poly(b)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self*(rat(1)/other)

    def remove_radial_zeros(self, n):
        # In the parameterization (a,b) the indicated coefficients a^i
        # with i<n vanish by the exact identities in the proof.
        out = {}
        for (i, j), v in self.terms.items():
            if i < n:
                require(v.has_zero(), ("contact", i, j, v))
            else:
                out[i-n, j] = v
        return Poly(out)

    def lower_bernstein(self):
        # Replace the coefficients by rigorous lower endpoints on [0,1]^2.
        # Multiply by a common positive factor to do all checks as integers.
        require(bool(self.terms), "nonzero polynomial")
        n, m = map(max, zip(*self.terms))
        xw = [[comb(k, i)*factorial(i)*factorial(n-i)
               for i in range(n+1)] for k in range(n+1)]
        yw = [[comb(l, j)*factorial(j)*factorial(m-j)
               for j in range(m+1)] for l in range(m+1)]
        b = [[0]*(m+1) for _ in range(n+1)]
        for (i, j), v in self.terms.items():
            for k in range(i, n+1):
                b[k][j] += v.a*xw[k][i]
        return [[sum(v*t for v, t in zip(row, weights, strict=True))
                 for weights in yw] for row in b]


def halves(row):
    left, right = [], []
    n = len(row)-1
    while row:
        left.append(row[0] << n)
        right.append(row[-1] << n)
        row = [x+y for x, y in zip(row, row[1:])]
        n -= 1
    return left, right[::-1]


def verify(coeffs, depth=0, path=()):
    low = min(map(min, coeffs))
    if low >= 0:
        return 1, depth
    require(depth < 2, ("unresolved", path))
    require(all(coeffs[i][j] >= 0 for i, j in product((0, -1), repeat=2)),
            ("corner", path))
    count, md = 0, 0
    for y, horizontal in enumerate(zip(*(halves(row) for row in coeffs))):
        for x, column in enumerate(zip(*(halves(row) for row in zip(*horizontal)))):
            k, level = verify(list(zip(*column)), depth+1, path+((x,y),))
            count, md = count+k, max(md, level)
    return count, md


# Enclose the root of the shifted game polynomial.
s = around("5.1970424992900874862342952373", rat("1e-28"))


def cubic(m):
    return m**3-2*U*m*m-17*U**2*m+2*U**3


require(cubic(s.a) < 0 < cubic(s.b) and 5*U < s.a < s.b < 6*U, "cubic")
gamma = 4/(s-1)
v = s/2-1
u = v-gamma
require((v/(1+v)-2*(gamma-u)).has_zero(), "endpoint identity")
require((u/gamma).b < rat(".68").a, "upper branch")


def dot(row, vec):
    return sum(a*b for a, b in zip(row, vec, strict=True))


def params(second, t):
    # t is the unknown L for the first problem, q for the second.
    if not second:
        return rat("1.58"), rat(".211"), t, rat(0), rat(0)
    a = v-t
    b = 2*a-gamma
    return v, v-2*a*gamma/b, rat(1), t, -2*gamma*gamma/(b*b)


def equations(second, point):
    H, t, z = point
    V, W, L, q, rate = params(second, t)
    nu = (1+V)*v/(1+v)
    d, r = u+H-W, 1+V*z
    x, j = gamma*gamma/(d*d), nu/(r*r)+q
    A = W-q+u-gamma*gamma/d+nu*z/r+q*z
    C = A+L-H
    E = A*C-L*H*z
    Ez = j*(A+C)-L*H
    Eh = x*(A+C)-A-L*z
    mid = [A-H*z, j-H, x-z]
    if second:
        k = rate*(1-x)-1+z
        mid = [k*(A+C), A+C+2*j*k, 2*x*rate*(A+C)/d+(2*x-1)*k]
    mixed = j*(2*x-1)-L
    jac = [[Eh, mid[0], Ez],
           [mixed, mid[1], 2*j*j-2*V*(j-q)*(A+C)/r],
           [2*x*(x-1)-2*x*(A+C)/d, mid[2], mixed]]
    return [E, Ez, Eh], jac


CENTERS = [
    (".754189501290726982547256", ".782410767205427989452268", ".112100474372125227627893"),
    (".806138533881848822524500", ".065268671958798776528893", ".169208737152251204296704"),
]
PRECOND = [
    (100, ((363, -36, -82), (629, 0, 0), (-78, 80, -36))),
    (10000, ((15603, -7721, -3140), (-13152, 0, 0), (-15720, 11743, -7721))),
]
LIMITS = [
    ("0.78241076720542798945225", "0.78241076720542798945228"),
    ("0.06526867195879877652888", "0.06526867195879877652891"),
]


def root(second, radius="1e-23"):
    r = rat(radius)
    center = list(map(rat, CENTERS[second]))
    box = [around(x, r) for x in center]
    den, m = PRECOND[second]
    F = equations(second, center)[0]
    jac = equations(second, box)[1]
    residual = max((dot(row, F)/den).mag() for row in m)
    norm = max(sum((int(i == j)-dot(row, col)/den).mag()
                   for j, col in enumerate(zip(*jac))) for i, row in enumerate(m))
    # A norm below one also proves the preconditioning matrix is invertible.
    require(residual < rat("1e-24").a and norm < rat(".01").a and
            residual*U+norm*r.a < r.a*U, "self-map and contraction")
    lo, hi = LIMITS[second]
    require(rat(lo).b < box[1].a < box[1].b < rat(hi).a, "printed enclosure")
    return box


class Contact:
    def __init__(self, second):
        self.second = second
        H, t, z = root(second)
        self.V, W, self.L, q, _ = params(second, t)
        self.W, self.w = W, W-q
        self.nu = (1+self.V)*v/(1+v)
        y = gamma/(u+H-W)
        x = y*y
        rho = y*(1-z).root()-z.root()*(1-x).root()
        self.k = self.w*((1-z)/x).root()/rho
        M = self.L-x*self.k*self.k/self.w
        K = (x*z*(1-x)*(1-z)).root()*(M+self.k)
        self.d = K+M*(1-x)*(1-z)-z*(1-z)/5
        self.x, self.y, self.z = x, y, z
        require((y-rat(".68")).a > 0 and (rat(".86")-y).a > 0 and
                0 < z.a < z.b < x.a < x.b < U and rho.a > 0 and K.a > 0, "contact")
        A = W-q+u-gamma*gamma/(u+H-W)+self.nu*z/(1+self.V*z)+q*z
        C = A+self.L-H
        require(min(A.a, C.a, self.L.a, H.a, self.w.a) > 0, "top eigenvalue")
        require((H*x+self.L*(1-rho*rho)-self.L-A).has_zero(), "angle check")
        self.slopes = list(map(rat, (".45", "1.54", ".4", "-.4") if second
                               else (".5", "1.24", ".77", ".26")))
        lo, hi = rat(".68"), rat(".86")
        require((self.L-self.slopes[1]*lo*lo).a > 0, "lower multiplier")
        for p in [lo, hi]:
            require((self.d+self.slopes[3]*(p*p-x)).a > 0, "middle multiplier")

    def tests(self, strip, y, z):
        """Return B₁, (1+Vz)Q₁ and the determinant times 1+Vz."""
        x = y if strip == 0 else y*y
        kl, slope, dk, dd = self.slopes
        if strip == 0:
            ell = (gamma*gamma/u-u)*x
            k, d = kl, self.L-slope*x
        else:
            ell = 2*gamma*y-u*(1+x)
            if strip == 1:
                k, d = self.k-dk*(x-self.x), self.d+dd*(x-self.x)
            else:
                k, d = rat(".36"), (1-x)*(rat(".35")+rat(".95")*(1-x))
        M = self.L-x*k*k/self.w
        e, J, den = z*(1-z)/5, (1-x)*(1-z), 1+self.V*z
        B = d+e-M*J
        Q = den*(M*(1-x*z)+self.W*(z-x)-ell+2*k*x*(1-z)-d-e)+self.nu*z
        F = B*Q-den*x*z*J*(M+k)*(M+k)
        return B, Q, F

    def domains(self):
        """Replace the rectangles by pairs of triangles with a common vertex."""
        a, t = Poly({(1, 0): 1}), Poly({(0, 1): 1})
        l, h = rat(".68"), rat(".86")
        for idx, yy, zz, ends, stops, orders in [
                (0, rat(0), rat(0), [l*l], [rat(1)], (1, 1, 2)),
                (1, self.y, self.z, [l, h], [rat(0), rat(1)], (0, 0, 2)),
                (2, rat(1), rat(0), [h], [rat(".5")], (1, 0, 1)),
                (2, rat(1), rat(1), [h], [rat(".5")], (1, 1, 2))]:
            for y1, z1 in product(ends, stops):
                for dy, dz in [(a, a*t), (a*t, a)]:
                    yield idx, yy+(y1-yy)*dy, zz+(z1-zz)*dz, orders

    def check(self):
        counts = [[0, 0, 0] for _ in range(3)]
        for i, (idx, y, z, orders) in enumerate(self.domains()):
            for j, (p, m) in enumerate(zip(self.tests(idx, y, z), orders, strict=True)):
                n, d = verify(p.remove_radial_zeros(m).lower_bernstein(), path=(i, j))
                row = counts[idx]
                row[0] += 1
                row[1] += n
                row[2] = max(row[2], d)
        return counts


def main():
    for i, name in enumerate(("lambda", "q")):
        counts = Contact(i).check()
        lo, hi = LIMITS[i]
        print(lo, "<", name, "<", hi)
        for label, (n, k, d) in zip(("low", "middle", "high"), counts, strict=True):
            print(label, n, "checks,", k, "boxes, depth", d)
    print("Both sharp coefficients verified.")


if __name__ == "__main__":
    main()
