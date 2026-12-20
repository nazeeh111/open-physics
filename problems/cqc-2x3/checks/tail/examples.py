"""Rational enclosures for the spectral examples, with exact zero weights."""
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


def ln_unit(x):
    """Natural logarithm on [1,2] by twice the atanh series."""
    x = wrap(x)
    require(1 <= x.l <= x.u <= 2, "logarithm on [1,2]")
    y = (x-1)/(x+1)
    y2 = sq(y)
    p, total = y, Box(0)
    for k in range(40):
        total += p/(2*k+1)
        p *= y2
    return 2*(total+Box(0,p.u/(81*(1-y2.u))))


LN2 = ln_unit(2)


def logbit(a):
    require(a > 0, "strictly positive logarithm argument")
    k = 0
    while a < 1:
        a *= 2
        k -= 1
    while a >= 2:
        a /= 2
        k += 1
    return k+ln_unit(a)/LN2


def bit(p):
    p = wrap(p)
    if p.l == p.u == 0:
        return Box(0)
    return -p*Box(logbit(p.l).l,logbit(p.u).u)


def H(p):
    require(all(wrap(t).l >= 0 for t in p), "positive spectrum")
    mass = sum(wrap(t) for t in p)
    require(mass.l <= 1 <= mass.u, "unit mass")
    return sum(bit(t) for t in p)


def binary(t):
    return H([(1+t)/2,(1-t)/2])


def eig(a, b, off2):
    r = root(sq(a-b)+4*off2)
    return [(a+b+r)/2,(a+b-r)/2]


def interval(name, a, n):
    """Print and check a single outward interval in units of 10^-10 bit."""
    den = 10**10
    require(n < a.l*den and a.u*den < n+1, name)
    print(name, n, n+1)


def model(e,p,w,c):
    # The coherent term is gamma = c*(1+2i). The two active coordinates
    # are psi and phi. The four remaining directions have mass h each.
    a,b,h=(1-e)*p,(1-e)*(1-p),e/4
    A,B=a-h,b-h
    require(A>0 and B>0 and A*B>5*c*c, "active block above h")
    joint = eig(a,b,5*c*c)+[h]*4
    tau = eig(2*h+A*(1-w),2*h+B,5*c*c*(1-w))+[2*h+A*w]
    t = wrap(A*(1-2*w)+B)
    x = t/root(2)
    SA,SB,SC=binary(t),H(tau),H(joint)
    require(joint[1].l>h and sum(joint[2:])==e, "tail")
    C2 = (1+1/root(3))/2
    S2 = 1-C2
    measured = Box(0)
    for sign in (1,-1):
        law,means,table = [],[],[]
        for j in (0,1,-1):
            u = root(w*(S2/2 if j else C2))
            v = sign*(1 if j else -1)*root((1-w)*(C2/2 if j else S2))
            t0 = j*(c if sign==1 else -2*c)/root(2)
            pos = h+A*sq(v)+(B/2 if j else 0)+2*v*t0
            neg = h+A*sq(u)
            m = (pos-neg+2*sign*u*(A*v+t0))/root(2)
            q = pos+neg
            require(q.l>0 and q.l>max(abs(m.l),abs(m.u)),"positive table")
            law.append(q)
            means.append(m/q)
            table.extend([(q+m)/2,(q-m)/2])
        total = sum(q*v for q,v in zip(law,means,strict=True))
        require((total-x).l<=0<=(total-x).u,"mean")
        if c:
            for i in range(3):
                for j in range(i):
                    require(means[i].u<means[j].l or means[j].u<means[i].l,"distinct means")
        measured += binary(x)+H(law)-H(table)
    score = SC+measured-SA
    if c:
        require(x.l > F(1,5) and x.u < F(1,4),"bias")
        require(sum(sq(wrap(s)) for s in tau).l>F(27,80),"purity")
        require(SB.l>F(31,20),"Bob entropy")
    print("tail",e,"rank",sum(wrap(r).l>0 for r in joint))
    return (SB,score,SB-score)


DATA = [
    ((0,F(27,40),F(9,16),0),(15771082231,13692666670,2078415560)),
    ((0,F(3,5),F(11,20),F(1,50)),(15626841586,13462275864,2164565721)),
    ((F(1,25),F(3,5),F(11,20),F(1,50)),(15655826630,14100845018,1554981612)),
    ((F(7,100),F(3,5),F(11,20),F(1,50)),(15675886139,14313927113,1361959025))
]


if __name__ == "__main__":
    require(H([F(1),F(0)]).l==H([F(1),F(0)]).u==0, "zero eigenvalue")
    print("in units of 10^-10 bit")
    for args,bounds in DATA:
        for name,bound,n in zip(("S_B","D","G"),model(*map(F,args)),bounds,strict=True):
            interval(name,bound,n)
