"""Independent arithmetic controls of two conditional-action identities."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

# Axially separable four-dimensional fields, one fixed Lie direction.
L, J, P = 3, 4, 60
R = (J + 3) * L
assert R == 21 and P % (4 * L) == 0
roll = Counter(map(sum, product((-1, 0, 1), repeat=J)))
N = (2 * R + 1) ** 2
assert sum(roll.values()) == L ** J

def frame_control(kind, direction):
    # Loops and all 24 coordinate permutations reduce exactly to two
    # segment orders on the two varying axes with multiplicity 12 each.
    e = tuple(int(direction == i) for i in range(2))
    b = tuple(L * v for v in e)
    def potential(x):
        if kind == "gradient":
            a, c = (((v + 1)//L) % (P//L) for v in x)
            return a*a + 2*c - a*c
        return 0
    def edge(x, i):
        y = list(x)
        y[i] += 1
        if kind == "gradient":
            return potential(x) - potential(y)
        if kind == "harmonic":
            return int(i == 0 and x[0] % L == 1)
        if kind == "curl":
            return int(x[i] % L == 1)*(i + 1)*(x[1-i] % P)**2
        raise ValueError(kind)
    @lru_cache(None)
    def primitive(i, a, c):
        if not a:
            return 0
        u = a - 1 if a > 0 else a
        sign = 1 if a > 0 else -1
        return (primitive(i, a - sign, c)
                + sign*edge((u,c) if i == 0 else (c,u), i))
    def segment(i, a, b, c):
        return primitive(i, b, c) - primitive(i, a, c)
    def routes(x, y):
        return (segment(0,x[0],y[0],x[1]) + segment(1,x[1],y[1],y[0])
                + segment(1,x[1],y[1],x[0]) + segment(0,x[0],y[0],y[1]))
    def add(x,y):
        return x[0]+y[0], x[1]+y[1]
    origin = (0,0)
    def patch(c):
        points = list(product(*(range(t-R,t+R+1) for t in c)))
        def avg(x):
            return sum(routes(x,y) for y in points)
        base = avg(c)
        vals = {}
        for t in product(roll, repeat=2):
            x = add(c,t)
            # Scaled by 2N. The score gradient sums all ordered pairs.
            resid = avg(x)
            vals[t] = base - resid
            assert vals[t] + resid == base
            if kind == "gradient":
                assert vals[t] == 2*N*(potential(c)-potential(x))
            elif kind == "harmonic":
                assert vals[t] == 2*N*((t[0]+1)//L)
        assert vals[origin] == 0
        return vals
    a1, a2 = patch(origin), patch(b)
    out = 0
    for t in a1:
        walk = segment(direction,t[direction],t[direction]+L,t[1-direction])
        out += roll[t[0]]*roll[t[1]]*(a1[t] + 2*N*walk - a2[t])
    out = F(out,2*N*L**(2*J))
    if kind == "gradient":
        assert out == potential(origin) - potential(b) != 0
    if kind == "harmonic":
        assert out == 1 - direction
    if kind == "curl":
        assert out != 0
    return out

# Tiny integer polynomial ring. Tests the weighted Neumann identity
# with genuinely coupled potential and a non-product test polynomial.
class Poly(dict):
    def __add__(p,q):
        out = Poly(p)
        for k,a in q.items():
            out[k] = out.get(k,0)+a
        return out
    def __mul__(p,q):
        out=Poly()
        for (i,j),a in p.items():
            for (k,l),b in q.items():
                x=(i+k,j+l)
                out[x]=out.get(x,0)+a*b
        return out
    def __rmul__(p,n):
        return Poly({k:n*a for k,a in p.items()})
    def d(p,i):
        return Poly({(k-(i==0),l-(i==1)):a*(k,l)[i]
                     for (k,l),a in p.items() if (k,l)[i]})
    def integral(p):
        return sum(F(4*a,(k+1)*(l+1)) for (k,l),a in p.items()
                   if k%2 == l%2 == 0)


def box():
    one,x,y = (Poly({z:1}) for z in ((0,0),(1,0),(0,1)))
    r = 7*one + (-1)*x*x + (-1)*y*y + x*y
    a, b = one + (-1)*x*x, one + (-1)*y*y
    h = a*a*b*b*(one + 3*x + x*y)
    v = r*r*h
    # v_i = r u_i, hence L_i v = -v_ii - r_i u_i.
    u = [2*r.d(i)*h + r*h.d(i) for i in range(2)]
    g = [v.d(i).d(i) + r.d(i)*u[i] for i in range(2)]
    for w in ((1,4),(25,1),(4,9)):
        lhs=rhs=mixed=F(0)
        for i,j in product(range(2),repeat=2):
            lhs += w[i]*(r*g[i]*g[j]).integral()
            a = v.d(i).d(j)
            rhs += w[i]*(r*a*a).integral()
            k = r.d(i)*r.d(j) + (-1)*r*r.d(i).d(j)
            t = w[i]*(r*k*u[i]*u[j]).integral()
            rhs += t
            if i != j:
                mixed += t
        assert lhs == rhs > 0 and mixed != 0
    return "three weighted identities, nonzero mixed terms"


if __name__ == "__main__":
    for kind in ("gradient","harmonic","curl"):
        print(kind,*(frame_control(kind,i) for i in range(2)))
    print(box())
