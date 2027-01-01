"""Check the worked example and the two rectangles. Python 3.11+, no dependencies.

All arithmetic uses integers and exact fractions. The field basis for the
measurement calculation is 1, sqrt(2), sqrt(-3), sqrt(-6), in that order.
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
            ans[i^j] += self[i]*K(other)[j]*(2 if i&j&1 else 1)*(-3 if i&j&2 else 1)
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
    u,v = (7,1),(-1,7)
    orthogonal([u,v],50)
    # Columns without their common normalization sqrt(50).
    cols = [tensor(u,f[0]),tensor(v,f[1])]
    orthogonal(cols,50)
    c = K(0,F(1,6))
    mat = [[K(F(2,3)),c],[c,K(F(1,3))]]
    check(mat[0][0]*mat[1][1]+(-1)*c*c == K(F(1,6)))
    rho = [[sum(cols[k][i]*mat[k][l]*cols[l][j].conj()*F(1,50)
                for k,l in product(range(2),repeat=2))
            for j in range(6)] for i in range(6)]
    check(sum(rho[i][i] for i in range(6)) == K(1))
    for i,j in product(range(6),repeat=2):
        check(rho[i][j] == rho[j][i].conj())
    # Partial transpose on Bob. A negative eigenvalue witnesses entanglement.
    pt = [[rho[3*(i//3)+j%3][3*(j//3)+i%3] for j in range(6)] for i in range(6)]
    neg = [s+(-1)*t for s,t in zip(tensor(u,f[1]),tensor(v,f[0]))]
    check(inner(neg,neg) == K(100))
    check([sum(a*b for a,b in zip(row,neg)) for row in pt] == [(-1)*c*x for x in neg])
    ra = [[sum(rho[3*i+t][3*j+t] for t in range(3))
           for j in range(2)] for i in range(2)]
    rb = [[rho[i][j]+rho[i+3][j+3] for j in range(3)] for i in range(3)]
    for state,bs,n,ev in [(ra,[u,v],50,[2,1]),(rb,f,1,[2,1,0])]:
        for vec,weight in zip(bs,ev):
            check(expect(vec,state) == K(F(n*weight,3)))
            check([sum(x*y for x,y in zip(row,vec)) for row in state]
                  == [K(F(x*weight,3)) for x in vec])
    p = [expect(tensor(x,y),rho)*150 for x,y in product(e,f)]
    check(p == list(map(K,[98,1,0,2,49,0])))
    q = [expect(tensor(x,y),rho)*F(1,2) for x,y in product(a,b)]
    t = [K(F(41,75),F(j,25)) for j in (4,-2,-2)]
    check(q == t + [1+(-1)*x for x in t])
    check(sum(q[:3])*F(2,3)+(-1) == K(F(7,75)))
    check(sum(p[:3])*F(1,75)+(-1) == K(F(8,25)))
    print("Both MUB pairs, partial transpose, marginals and all twelve cells agree.")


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
    v = F(41,75)
    lamb = [F(1,2)+r/6 for r in root(3)]
    f = [v+4*r/25 for r in root(2)]
    g = [v-2*r/25 for r in reversed(root(2))]
    m = h(F(1,3))
    q = linear((1,m),(-F(99,150),h(F(1,99))),(-F(51,150),h(F(2,51))))
    r = linear((1,h(v)),(-F(1,3),entropy(f)),(-F(2,3),entropy(g)))
    joint = linear((2,m),(-1,entropy(lamb)))
    gap = linear((1,joint),(-1,q),(-1,r))
    for name,(a,b),n in zip(["I_Q","I_R","I_AB","G"],[q,r,joint,gap],
                             [783378162431,77948219884,1092584116859,231257734543]):
        check(n < a*10**12 <= b*10**12 < n+1)
        print(f"{name} lies strictly between {n} and {n+1} in units of 10^-12 bit.")


def geometry():
    for a,c,rate in [(F(2,25),F(2,5),F(21,1562500000021)),
                     (F(1,25),F(17,40),F(1311,400000000001311))]:
        t = a*a*(1-c*c)/400000000
        check(t/(1+t) == rate)
    endpoints = [2500,2625,2750,2875,3000,3125,3250,3500,3750,4000]
    check(all(u<v for u,v in zip(endpoints,endpoints[1:])))
    x,z = F(7,75),F(8,25)
    check(F(2,25)<x<F(3,25))
    check([i for i,(l,r) in enumerate(zip(endpoints,endpoints[1:]),1306)
           if l <= z*10000 <= r] == [1311])
    print("Coefficients checked. The example lies inside row 1311.")


if __name__ == "__main__":
    example()
    entropies()
    geometry()
