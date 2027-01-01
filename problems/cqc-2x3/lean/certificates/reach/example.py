"""Check the worked example at purity 3/5. Python 3.11+, no dependencies.

All arithmetic uses integers and exact fractions. The field basis for the
measurement calculation is 1, sqrt(47), sqrt(-3), sqrt(-141), in that order.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import product

def check(condition):
    if not condition:
        raise ValueError("verification failed")


class K(tuple):
    def __new__(cls, a=0, b=0, c=0, d=0):
        return a if isinstance(a, cls) else tuple.__new__(cls, map(F, (a,b,c,d)))

    def __add__(self, other):
        return K(*(x+y for x,y in zip(self, K(other))))

    __radd__ = __add__

    def __mul__(self, other):
        ans = [F(0)]*4
        for i,j in product(range(4), repeat=2):
            ans[i^j] += self[i]*K(other)[j]*(47 if i&j&1 else 1)*(-3 if i&j&2 else 1)
        return K(*ans)

    __rmul__ = __mul__

    def conj(self):
        a,b,c,d = self
        return K(a,b,-c,-d)


def inner(u, v):
    return sum(K(x).conj()*y for x,y in zip(u,v,strict=True))


def tensor(u, v):
    return [K(x)*y for x in u for y in v]


def expect(w, rho):
    return inner(w,[sum(x*y for x,y in zip(r,w)) for r in rho])


def orthogonal(basis, norm):
    for i,u in enumerate(basis):
        for j,v in enumerate(basis):
            check(inner(u,v) == K(norm if i == j else 0))


def unbiased(a,b):
    for u,v in product(a,b):
        t = inner(u,v)
        check(t.conj()*t*len(a) == inner(u,u)*inner(v,v))


def example():
    e = [(1,0),(0,1)]
    f = [(1,0,0),(0,1,0),(0,0,1)]
    w = K(F(-1,2),0,F(1,2))
    a = [(1,1),(1,-1)]
    b = [(1,1,1),(1,w,w*w),(1,w*w,w)]
    for basis,size in [(e,1),(f,1),(a,2),(b,3)]:
        orthogonal(basis,size)
    unbiased(e,a)
    unbiased(f,b)
    # rho = (|v><v| + 11 |u><u|)/85, in computational order.
    v = [K(0,1),K(),K(),K(),K(4),K()]
    u = tensor(a[0],f[2])
    check(inner(v,v)==K(63) and inner(u,u)==K(2) and inner(v,u)==K(0))
    def apply(matrix,w):
        return [sum(x*y for x,y in zip(row,w,strict=True)) for row in matrix]
    rho = [[(v[i]*v[j].conj()+11*u[i]*u[j].conj())*F(1,85)
            for j in range(6)] for i in range(6)]
    check(sum(rho[i][i] for i in range(6))==K(1))
    for i,j in product(range(6),repeat=2):
        check(rho[i][j]==rho[j][i].conj())
    null = [[K(4),K(),K(),K(),K(0,-1),K()],tensor(e[0],f[1]),
            tensor(e[1],f[0]),tensor(a[1],f[2])]
    basis = [v,u,*null]
    for i,j in product(range(6),repeat=2):
        check((i==j)==(inner(basis[i],basis[j])!=K(0)))
    for w,weight in zip(basis,[63,22,0,0,0,0],strict=True):
        check(apply(rho,w)==[x*F(weight,85) for x in w])
    pt = [[rho[3*(i//3)+j%3][3*(j//3)+i%3] for j in range(6)] for i in range(6)]
    neg = [K(x) for x in (0,1,0,-1,0,0)]
    check(apply(pt,neg)==[x*K(0,F(-4,85)) for x in neg])
    ra = [[sum(rho[3*i+t][3*j+t] for t in range(3))
           for j in range(2)] for i in range(2)]
    rb = [[rho[i][j]+rho[i+3][j+3] for j in range(3)] for i in range(3)]
    check([[v*85 for v in row] for row in ra]==[[K(58),K(11)],[K(11),K(27)]])
    check(ra[0][0]*ra[1][1]+(-1)*ra[0][1]*ra[1][0]==K(F(1,5)))
    check(sum(ra[i][j]*ra[j][i] for i,j in product(range(2),repeat=2))==K(F(3,5)))
    for i,j in product(range(3),repeat=2):
        check(rb[i][j]*85==K([47,16,22][i] if i==j else 0))
    p = [expect(tensor(x,y),rho)*85 for x,y in product(e,f)]
    check(p==list(map(K,[47,0,11,0,16,11])))
    # Each raw tensor has squared norm 6. Return 3 times the R table.
    q = [expect(tensor(x,y),rho)*F(1,2) for x,y in product(a,b)]
    t = [K(F(107,170),F(j,85)) for j in (4,-2,-2)]
    check(q==t+[1+(-1)*x for x in t])
    check(sum(q[:3])*F(2,3)+(-1)==K(F(22,85)))
    check(sum(p[:3])*F(2,85)+(-1)==K(F(31,85)))
    print("Both measurement pairs, the full spectrum, marginals and twelve probabilities agree.")


def root(n):
    m = 10**19
    a = isqrt(n*m*m)
    check(a*a < n*m*m < (a+1)**2)
    return F(a,m), F(a+1,m)


def logbounds(y):
    check(1 <= y <= 2)
    v = (y-1)/(y+1)
    s = sum(2*v**j/j for j in range(1,45,2))
    return s, s+2*v**45/(45*(1-v*v))


def bits(t):
    if t == 0:
        return F(0),F(0)
    check(0 < t <= 1)
    n = 0
    y = t
    while y < 1:
        y *= 2
        n += 1
    a,b = logbounds(y)
    c,d = logbounds(F(2))
    return t*(n-b/c), t*(n-a/d)


def linear(*terms):
    out = [F(0),F(0)]
    for coef,pair in terms:
        for j in range(2):
            out[j] += coef*pair[j if coef>=0 else 1-j]
    return tuple(out)


def h(x):
    return linear((1,bits(x)),(1,bits(1-x)))


def entropy(pair):
    a,b = pair
    if 0 < a <= b <= F(1,2):
        return h(a)[0],h(b)[1]
    check(F(1,2) <= a <= b < 1)
    return h(b)[0],h(a)[1]


def entropies():
    v = F(107,170)
    lamb = [F(1,2)+r/10 for r in root(5)]
    f = [v+4*r/85 for r in root(47)]
    g = [v-2*r/85 for r in reversed(root(47))]
    q = linear((1,h(F(58,85))),(-1,(F(22,85),F(22,85))))
    r = linear((1,h(v)),(-F(1,3),entropy(f)),(-F(2,3),entropy(g)))
    joint = linear((1,entropy(lamb)),(F(63,85),h(F(47,63))))
    gap = linear((1,joint),(-1,q),(-1,r))
    check(bits(F(0))==bits(F(1))==(0,0))
    check(gap[0] > q[1]*r[1]/10**10 > 0)
    for name,(a,b) in zip(["I_Q","I_R","I_AB","G"],[q,r,joint,gap],strict=True):
        n = a*10**12//1
        check(n < a*10**12 <= b*10**12 < n+1)
        print(f"{name} lies strictly between {n} and {n+1} in units of 10^-12 bit.")


if __name__=="__main__":
    example()
    entropies()
