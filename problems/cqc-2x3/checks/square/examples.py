"""Exact outward intervals for the two mixed-state examples (Python 3.9+)."""
from fractions import Fraction as F
from math import isqrt


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


DEN = 10**40


def down(q):
    return F(q * DEN // 1, DEN)


class Box:
    """Rational endpoints rounded outwards, to limit integer sizes."""
    def __init__(self, a, b=None):
        a = F(a)
        b = a if b is None else F(b)
        require(a <= b, "endpoints")
        self.l, self.u = down(a), -down(-b)

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __add__(self, y):
        y = wrap(y)
        return Box(self.l + y.l, self.u + y.u)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-wrap(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = wrap(y)
        a = [x*t for x in (self.l, self.u) for t in (y.l, y.u)]
        return Box(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = wrap(y)
        require(y.l > 0, "division")
        return self * Box(1/y.u, 1/y.l)

    def __rtruediv__(self, y):
        return wrap(y) / self


def wrap(x):
    return x if isinstance(x, Box) else Box(x)


def sq(x):
    return x*x


def root(x):
    x = wrap(x)
    require(x.l >= 0, "square root")
    a = isqrt(x.l * DEN**2 // 1)
    b = isqrt(x.u * DEN**2 // 1) + 1
    require(a*a <= x.l * DEN**2 and b*b >= x.u * DEN**2, "root bracket")
    return Box(F(a, DEN), F(b, DEN))


def logtwo():
    t = F(1, 3)
    s = sum(2*t**(2*i+1)/(2*i+1) for i in range(48))
    return Box(s, s+2*t**97/(1-t*t))


def g(x):
    y = sq(wrap(x))
    require(y.u < 1, "entropy series")
    t = y
    h = Box(0)
    for j in range(1, 49):
        h += t/(2*j*(2*j-1))
        t *= y
    return h + Box(0, t.u/(1-y.u))


def mixed(u, v):
    return g(root(sq(u)+sq(v))) - g(u) - g(v)


def check(name, x, a, b):
    require(F(a) < x.l and x.u < F(b), name)
    m = 10**12
    def decimal(k):
        return ("-" if k < 0 else "") + f"{abs(k)//m}.{abs(k)%m:012d}"
    print(name, decimal(x.l*m//1), decimal(-(-x.u*m//1)))


def trial(noise):
    t = Box(noise)
    s, e = Box("0.5"), Box("0.05")
    v1 = root(sq(s)+sq(e)+root(2)*s*e*3/4)
    v2 = root(sq(s)+sq(e)-root(2)*s*e*3/4)
    m = 1-t
    vals = [m*(1+u)/4 for u in (v1, -v1, v2, -v2)] + [t/2]*2
    require(all(x.l >= 0 for x in vals), "positivity")
    require(sum(x.l > 0 for x in vals) == (6 if noise else 4), "rank")
    require(sum(vals).l <= 1 <= sum(vals).u, "trace check")
    print("flag", noise, "positive eigenvalues", sum(x.l > 0 for x in vals))
    x = m*s/2
    w, f = m/2, (1+t)/2
    c = m/(1+t)
    h = root(Box(3)/8)
    u, v = s*(1-h)/2, s*(1+h)/2
    J = w*mixed(u, v)+f*mixed(c*v, c*u)-mixed(x, x)
    iq = m*(g(v1)+g(v2))/2 - g(root(2)*x)
    M = 2*(w*g(u)+f*g(c*v))-2*g(x)
    actual = (iq-M)/logtwo()

    def gram(left, right, flag):
        return (m*(left+right*(1+s))/4+t*flag/2,
                m*(left+right*(1-s))/4+t*flag/2,
                m*(left+right*root(1-sq(s)))/4+t*flag/2)
    def det(T):
        return T[0]*T[1]-sq(T[2])
    G = gram(1, 1, 1)
    H = gram((1-h)/2, (1+h)/2, 0)
    tr = (G[1]*H[0]+G[0]*H[1]-2*G[2]*H[2])/det(G)
    spread = root(sq(tr)-4*det(H)/det(G))
    gamma = (1-root(sq(G[0]-G[1])+4*sq(G[2])))/2
    require(gamma.l > 0, "invertible Gram matrix")
    need = 1+spread-root(Box(8)/3)
    require(need.u < 0, "equal-weight correction vanishes")
    gain = (5+2*spread-root(Box(107)/3))/5
    require(gain.l > 0, "unequal-weight correction")
    rhs = (J+(2-root(2))*gamma*gain)/logtwo()
    if noise:
        check("J (nats)", J, "-.000386", "-.000385")
        check("bound (bits)", rhs, ".0002143", ".0002144")
        check("gap (bits)", actual, ".0661264", ".0661265")
    else:
        check("J (nats)", J, "-.000420", "-.000419")
        check("bound (bits)", rhs, ".0001215", ".0001216")
        check("gap (bits)", actual, ".0624153", ".0624154")


if __name__ == "__main__":
    trial(0)
    trial(F(1, 50))
