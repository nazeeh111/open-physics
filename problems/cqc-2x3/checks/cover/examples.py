"""Exact mixed-state and boundary checks, independent of the interval verifier.

A pair (a,b) denotes a+b*omega, omega^2+omega+1=0. We use integer
coordinates and put all vector normalizations into the final denominator.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product

O = (0, 0)
I = (1, 0)
roots = (I, (0, 1), (-1, -1))


def need(p, error):
    if not p:
        raise ArithmeticError(error)


def add(*args):
    return sum(a for a,b in args), sum(b for a,b in args)


def scale(n, v):
    return n*v[0], n*v[1]


def mul(v, w):
    a,b = v
    c,d = w
    return a*c-b*d, a*d+b*c-b*d


def conj(v):
    a,b = v
    return a-b, -b


def inner(v, w):
    return add(*(mul(conj(x), y) for x,y in zip(v,w)))


def real(v):
    need(v[1] == 0, "expected a real number")
    return v[0]


def norm(v):
    return real(mul(conj(v), v))


def tensor(v,w):
    return [mul(x,y) for x,y in product(v,w)]


def plus(a, v, b, w):
    return [add(scale(a,x),scale(b,y)) for x,y in zip(v,w)]


def standard(n):
    return [[(int(i==j),0) for i in range(n)] for j in range(n)]


def check_basis(v, d):
    n = len(v)
    need(d>0 and all(len(row)==n for row in v), "basis dimensions")
    for i,j in product(range(n),repeat=2):
        need(inner(v[i],v[j]) == (d*int(i==j),0), "not a basis")


def check_mub(v,d,w,e):
    check_basis(v,d)
    check_basis(w,e)
    need(len(v)==len(w), "mismatched bases")
    for x,y in product(v,w):
        need(len(v)*norm(inner(x,y))==d*e, "unbiasedness")


def mixture(v, weights):
    return [[add(*(scale(m, mul(a[i],conj(a[j]))) for a,m in zip(v,weights)))
             for j in range(len(v))] for i in range(len(v))]


def quadratic(M, w):
    return real(inner(w,[add(*(mul(a,b) for a,b in zip(row,w))) for row in M]))


def born(rho, z, q, d, total):
    probs = [[F(quadratic(rho,tensor(a,b)),d*total) for b in q] for a in z]
    need(min(sum(probs,[]))>=0 and sum(sum(probs,[]))==1,"table")
    return probs


# At p>0 evaluate -log(p) by binary reduction. The series bounds are
# exact, with one final outward rounding of the log to a multiple of 2^-170.
UNIT = 2**170


def log_bounds(q):
    need(1<=q<=2, "log input")
    x = (q-1)/(q+1)
    p = x
    v = 0
    for j in range(56):
        v += 2*p/(2*j+1)
        p *= x*x
    return F(v*UNIT//1,UNIT), F(-(-(v+2*p/(113*(1-x*x)))*UNIT//1),UNIT)


LN2 = log_bounds(F(2))


@cache
def bits(p):
    need(0<=p<=1, "mass")
    if not p:
        return F(0),F(0)
    k = max(0,p.denominator.bit_length()-p.numerator.bit_length()-1)
    t = 2**k*p
    while t < 1:
        t *= 2
        k += 1
    a,b = log_bounds(t)
    return p*(k-b/LN2[0]), p*(k-a/LN2[1])


def term(sign, values):
    need(sum(values)==1, "distribution")
    a,b = map(sum,zip(*(bits(p) for p in values)))
    return (a,b) if sign==1 else (-b,-a)


def gap(p, q, r, tables):
    terms = [term(1,p), term(1,q), term(-1,r)]
    for table in tables:
        terms.append(term(1,sum(table,[])))
        terms.append(term(-1,list(map(sum,table))))
        terms.append(term(-1,list(map(sum,zip(*table)))))
    lo,hi = map(sum,zip(*terms))
    need(0<=hi-lo<F(1,2**145), "log precision")
    return lo,hi


def state(weights, rotated=True):
    za, xa = standard(2), [[I,I],[I,(-1,0)]]
    qb = standard(3)
    rb = [[roots[i*j%3] for i in range(3)] for j in range(3)]
    check_mub(za,1,xa,2)
    check_mub(qb,1,rb,3)
    # a=(15,5+i sqrt(3)), b=(-5+i sqrt(3),15)
    a,b = [(15,0),(6,2)],[(-4,2),(15,0)]
    check_basis([a,b],253)
    v = (1,2,3)
    rays = [[(7*int(i==j)-(v[i]*v[j] if rotated else 0),0) for i in range(3)] for j in range(3)]
    check_basis(rays,49)
    modes = []
    for u,w in ((2,1),(1,-2)):
        for i in range(3):
            modes.append(plus(u,tensor(a,rays[i]),w,tensor(b,rays[(i+1)%3])))
    n = 253*49*5
    check_basis(modes,n)
    m = sum(weights)
    need(len(weights)==6 and all(type(x) is int and x>=0 for x in weights) and m>0,"positive spectrum")
    rho = mixture(modes,weights)
    for i,j in product(range(6),repeat=2):
        need(rho[i][j]==conj(rho[j][i]), "Hermitian")
    need(real(add(*(rho[i][i] for i in range(6))))==m*n, "trace")
    A = [[add(*(rho[3*i+k][3*j+k] for k in range(3))) for j in range(2)] for i in range(2)]
    B = [[add(*(rho[i+3*k][j+3*k] for k in range(2))) for j in range(3)] for i in range(3)]
    p = [4*sum(weights[:3])+sum(weights[3:]),sum(weights[:3])+4*sum(weights[3:])]
    q = [4*weights[i]+weights[i+3]+weights[(i-1)%3]+4*weights[3+(i-1)%3] for i in range(3)]
    need(A == mixture([a,b],[49*t for t in p]), "Alice spectrum")
    need(B == mixture(rays,[253*t for t in q]), "Bob spectrum")
    tables = [born(rho,xa,rb,6,n*m),born(rho,za,qb,1,n*m)]
    x,z = [sum(t[0])-sum(t[1]) for t in tables]
    need(x==F(150*(p[0]-p[1]),253*5*m) and z==F(197*(p[0]-p[1]),253*5*m),"means")
    absent = sum(t[0][i]+t[1][i]==0 for t in tables for i in range(3))
    l,h = gap([F(r,5*m)for r in p],[F(r,5*m)for r in q],[F(r,m)for r in weights],tables)
    need(l>0, "positive gap")
    k = 10**10
    lo,hi = l*k//1,-(-h*k//1)
    need(hi==lo+1, "rounding")
    rank = sum(t>0 for t in weights)
    print(rank, x,z, absent, "empty columns, 10^10 G_2 in",lo,hi,flush=True)
    return lo,hi,absent,l,h


def main():
    for r in range(1,7):
        w = [11,7,5,2,1,1]
        v = state(w[:r]+[0]*(6-r),r!=1)
        need(v[2]==int(r==1),"empty column count")
        if r==5:
            five = v
    # A nonzero eigenvalue below 2^-100, distinct from rank five.
    m = 2**100
    tiny = state([11*m,7*m,5*m,2*m,m,1])
    delta = five[3]-tiny[4],five[4]-tiny[3]
    need(delta[0]>0, "small eigenvalue not detected")
    print("10^32 times the gap decrease in", delta[0]*10**32//1, -(-delta[1]*10**32//1))
    for f in [lambda: state([10,2,-1,0,0,0]),
              lambda: check_mub(standard(3),1,standard(3),1)]:
        try:
            f()
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError("bad control accepted")


if __name__=="__main__":
    main()
