"""Rational enclosures for three states on the same plane and line."""
from fractions import Fraction as F
from math import isqrt, lcm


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


# A Gaussian integer is a pair (real, imaginary). Use common denominators
# only for the scalar entropy sum. All matrix powers below are exact.
def product(A, B):
    def entry(i, j):
        x = y = 0
        for k in range(4):
            a, b = A[i][k]
            c, d = B[k][j]
            x += a*c - b*d
            y += a*d + b*c
        return (x, y)
    return [[entry(i, j) for j in range(4)] for i in range(4)]


T = [F(-3,50), F(0), F(2,25)]
zdir = [F(-1,50), F(0), F(1)]
xdir = [F(47,50), F(1,100), F(-7,20)]
bias = F(1,4)
w = F(1,10)
kappa = F(1,10)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def plane_entropy():
    require(dot(T, T) == w*w and 2*bias*bias < F(355,1000)**2, "marginals")
    for a in (xdir,zdir):
        require(dot(a,a) < F(101,100)**2, "perturbation")
    mu = F(9,100)
    require((1-w)*(1-F(355,1000))/4 - kappa*F(101,100)/2 > mu, "positive floor")
    def term(i, j):
        a,b = divmod(i,2)
        c,d = divmod(j,2)
        u,v = (1 if a==c else 0), (1 if a!=c else (-1)**a)
        # Real and imaginary coefficients of the Pauli matrices.
        real = [int(b!=d),0,(-1)**b*int(b==d)]
        imag = [0,b-d,0]
        e = zdir if a==c else xdir
        x = (u+bias*v)*(int(b==d)+dot(real,T)) + kappa*v*dot(real,e)
        y = (u+bias*v)*dot(imag,T) + kappa*v*dot(imag,e)
        return x/4, y/4
    a = [[term(i,j) for j in range(4)] for i in range(4)]
    f = lcm(*(t.denominator for row in a for cell in row for t in cell))
    A = [[(int(x*f),int(y*f)) for x,y in row] for row in a]
    require(sum(A[i][i][0] for i in range(4)) == f, "trace")
    require(all(A[i][j] == (A[j][i][0],-A[j][i][1])
        for i in range(4) for j in range(4)), "Hermitian")
    B = [[(int(i==j)*f-x,-y) for j,(x,y) in enumerate(row)] for i,row in enumerate(A)]
    m, h, div = 280, Box(0), f
    C = A
    for j in range(1,m+1):
        C = product(C,B)
        div *= f
        require(sum(C[i][i][1] for i in range(4)) == 0, "real trace")
        h += F(sum(C[i][i][0] for i in range(4)),j*div)
    return h+Box(0,(1-mu)**(m+1)/((m+1)*mu))


def comparison():
    H = sum(w**(2*i)/(2*i+1) for i in range(32))
    H = Box(H, H+w**64/(1-w*w))
    def metric(d):
        v = (dot(d,T)/w)**2
        return kappa**2*(v/(1-w**2)+H*(dot(d,d)-v))
    def holevo(d):
        val = -g(w)
        for j in (-1,1):
            r = [a + j*kappa*b/(1+j*bias) for a,b in zip(T,d,strict=True)]
            val += (1+j*bias)/2*g(root(dot(r,r)))
        return val

    def mixed3(u,v,y):
        return g(root(sq(u)+sq(v)+sq(y)))-g(u)-g(v)
    l = F(1,100)
    a,b = (1-l*l)/(1+l*l),2*l/(1+l*l)
    require(a*a+b*b==1, "plane")
    r2,r3 = root(2),root(3)
    Q = [(a,0,0),(b/r2,0,1/r2),(-b/r2,0,1/r2)]
    R = [(a/r3,0,r2/r3),(a/r3,b/r2,-1/root(6)),(a/r3,-b/r2,-1/root(6))]
    L = logtwo()
    entropy = plane_entropy()
    for rank in (4,5,6):
        exact = F(0) if rank==4 else F(9,20*2**1000+9)
        require((1-exact)*F(9,20)>=2**1000*exact, "threshold")
        if exact:
            require((1-exact)*F(9,20)==2**1000*exact, "endpoint")
        t = Box(exact)
        p = 1-t
        sy = root(F(7,8)) if rank==5 else Box(0)
        sf = Box(0) if rank==5 else L-g(root(F(1,8)))
        norm = root(F(1,8)+sq(t*sy))
        IQ = L-g(norm)+p*(L-g(w)-entropy)-t*sf

        def tables(V, axis):
            P,fx,fz,J,VX,VZ = Box(0),Box(0),Box(0),Box(0),Box(0),Box(0)
            values = []
            for ar,ai,c in V:
                r = [2*ar*c,-2*ai*c,ar*ar+ai*ai-c*c]
                tr = ar*ar+ai*ai+c*c
                m = p*(tr+dot(T,r))/2+t*(1-tr)
                dx,dz = [p*kappa*dot(d,r)/(2*m) for d in (xdir,zdir)]
                y = t*sy*(1-tr)/m
                u,v = dx+bias,dz+bias
                P += m
                require(m.l>F(1,5) and m.u<F(3,5), "marginal")
                values.append((u,v)[axis])
                fx += m*g(u)
                fz += m*g(v)
                VX += m*dx*dx
                VZ += m*dz*dz
                J += m*mixed3(u,v,y)
            require(P.l <= 1 <= P.u, "column mass")
            require(all(x.u<y.l or y.u<x.l for i,x in enumerate(values)
                        for y in values[:i]), "three distinct means")
            J -= mixed3(bias,bias,t*sy)
            return fx-g(bias),fz-g(bias),VX,VZ,J
        q,r = tables(Q,1),tables(R,0)
        gap = (IQ-q[1]-r[0])/L
        print("rank",rank)
        check("gap (bits)",gap,".000255715694",".000255715695")
        check("J_Q F",q[4],"-.000014","-.000013")
        check("J_R F",r[4],"-.000020","-.000019")
        check("crossed Z",p*holevo(zdir)-q[1]+r[4],"-.000007","-.000006")
        check("crossed X",p*holevo(xdir)-r[0]+q[4],"-.000004","-.000003")
        check("metric Z",p*metric(zdir)-q[3]-F(107,500)*r[3],"-.00025","-.00024")
        check("metric X",p*metric(xdir)-r[2]-F(107,500)*q[2],"-.00025","-.00024")

if __name__ == "__main__":
    comparison()
