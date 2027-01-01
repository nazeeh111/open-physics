"""Independent directed-interval check of the six-variable root.

Differentiate the original two-dimensional rational eigenvalue test directly.
Uses no polynomial coefficient arrays and only Python integer arithmetic.
"""
from fractions import Fraction as Q

N = 10**75


def check(x):
    if not x:
        raise ArithmeticError("interval check")


class I:
    def __init__(self, a, b=None):
        if isinstance(a, I):
            self.a, self.b = a.a, a.b
        elif b is not None:
            self.a, self.b = a, b
        else:
            self.a, self.b = N*a//1, -(-N*a//1)
        check(self.a <= self.b)

    def __neg__(self):
        return I(-self.b, -self.a)

    def __add__(self, v):
        t = I(v)
        return I(self.a+t.a, self.b+t.b)

    __radd__ = __add__

    def __sub__(self, v):
        return self+(-I(v))

    def __rsub__(self, v):
        return I(v)+(-self)

    def __mul__(self, v):
        t = I(v)
        p = [u*w for u in (self.a, self.b) for w in (t.a, t.b)]
        return I(min(p)//N, -(-max(p)//N))

    __rmul__ = __mul__

    def inv(self):
        check(self.a*self.b > 0)
        return I(N*N//self.b, -(-N*N//self.a))

    def bound(self):
        return max(abs(self.a), abs(self.b))

    def mid(self):
        return Q(self.a+self.b, 2*N)


class Jet:
    def __init__(self, x, d=None, h=None):
        self.x = I(x)
        self.d = d or [I(0)]*4
        self.h = h or [[I(0)]*4]*4

    @staticmethod
    def of(v):
        return v if isinstance(v, Jet) else Jet(v)

    def __add__(self, v):
        t = Jet.of(v)
        return Jet(self.x+t.x, [a+b for a, b in zip(self.d, t.d)],
                   [[a+b for a, b in zip(u, w)] for u, w in zip(self.h, t.h)])

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.x, [-a for a in self.d], [[-a for a in u] for u in self.h])

    def __sub__(self, v):
        return self+(-Jet.of(v))

    def __mul__(self, v):
        t = Jet.of(v)
        d = [a*t.x+b*self.x for a, b in zip(self.d, t.d)]
        h = [[a*t.x+b*self.x+self.d[i]*t.d[j]+self.d[j]*t.d[i]
              for j, (a, b) in enumerate(zip(u, w))]
             for i, (u, w) in enumerate(zip(self.h, t.h))]
        return Jet(self.x*t.x, d, h)

    __rmul__ = __mul__

    def __truediv__(self, v):
        t = Jet.of(v)
        w = t.x.inv()
        x = self.x*w
        d = [(a-x*b)*w for a, b in zip(self.d, t.d)]
        h = [[(a-x*b-d[i]*t.d[j]-d[j]*t.d[i])*w
              for j, (a, b) in enumerate(zip(u, z))]
             for i, (u, z) in enumerate(zip(self.h, t.h))]
        return Jet(x, d, h)


def test(r, h, y, f):
    D = 2+r*r
    N = D+h*h
    kappa = (D-h*h)/N
    C, G = D+h*(2+(-r)), D*(2+r+h)
    rho = (1+r)*(1+r)/D
    A = y*C*C/(4*D*N*(y+2+2*kappa))
    B = y*h*h*rho/(2*N*(y+2+2*kappa))
    plus = (G+h*C)*(G+h*C)/(4*D*N*N)
    minus = y*(G-h*C)*(G-h*C)/(4*D*N*N*(y+4-4*kappa*kappa))
    return (f-rho-A)*(f-B-plus-minus)-A*B


center = [Q(v, 10**42) for v in (
    1002411978978323382568556770273354809293700,
    205265042017956284536426321961186970349498,
    1583323864498403792319868412376960267424418,
    1879151099327691988297200433293813694330128,
    1557006222481797656166463499161029095421716,
    1587854456115766235382165459965551698146539)]


def system(radius):
    value, jac = [], []
    for k in (0, 2):
        axes = [k, k+1, 4, 5]
        args = [Jet(I(I(center[j]-radius).a, I(center[j]+radius).b),
                    [I(int(i == z)) for z in range(4)]) for i, j in enumerate(axes)]
        t = test(*args)
        value.extend([t.x, *t.d[:2]])
        for row in [t.d, *t.h[:2]]:
            jac.append([row[axes.index(i)] if i in axes else I(0) for i in range(6)])
    return value, jac


def inverse(jac):
    M = [[x.mid() for x in row]+[Q(int(i == j)) for j in range(6)]
         for i, row in enumerate(jac)]
    for i in range(6):
        k = max(range(i, 6), key=lambda j: abs(M[j][i]))
        M[k], M[i] = M[i], M[k]
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(6):
            if j != i:
                M[j] = [x-M[j][i]*v for x, v in zip(M[j], M[i])]
    return [[I(x) for x in row[6:]] for row in M]


def dot(a, b):
    return sum((v*w for v, w in zip(a, b)), I(0))


def run():
    small, large = Q(1, 10**30), Q(1, 10**6)
    value, mid = system(0)
    B = inverse(mid)
    _, tiny = system(small)
    _, wide = system(large)
    rho = max(dot(row, value).bound() for row in B)
    defect = max(sum((int(i == j)-dot(row, col)).bound()
                     for j, col in enumerate(zip(*tiny))) for i, row in enumerate(B))
    check(defect*100 < N and rho*10 < N*small)
    print("residual, contraction upper bounds", float(Q(rho, N)), float(Q(defect, N)))
    for k, n in [(0, 52228), (1, 52834)]:
        a, b = 3*k, 2*k
        check(wide[a+1][b].a > 0)
        det = wide[a+1][b]*wide[a+2][b+1]-wide[a+1][b+1]*wide[a+2][b]
        check(det.a > 0 and tiny[a][5].a > 0)
        slope = -tiny[a][4]*tiny[a][5].inv()
        check(n*N < 10**6*slope.a and 10**6*slope.b < (n+1)*N)
        print(k, "det(H) lower bound, slope", det.a/N, float(slope.mid()))


if __name__ == "__main__":
    run()
