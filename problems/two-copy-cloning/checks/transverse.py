"""Integer verification for two transverse binary alphabets in the two-copy cloning game."""
from itertools import product
from pathlib import Path
from fractions import Fraction as Qrat
import json
import math


D = 100000
V = ((1,1,0,0), (0,0,1,1), (1,0,1,0), (1,0,-1,0))
I = range(4)
DATA = Path(__file__).with_name("transverse.json")
CASES = {"cut": (Qrat(250,649), Qrat(125000,649*524),20),
         "mid": (Qrat(27,100), None,800),
         "edge": (Qrat(39,100), None,60)}


def decode(lst):
    assert len(lst) == 41 and all(type(x) is int for x in lst)
    R = lst[0]

    def sym(i):
        x,y,z = lst[i:i+3]
        return ((x,y), (y,z))

    P,Q,T,U = map(sym, range(1,13,3))
    W = [lst[i:i+4] for i in range(13,29,4)]
    A,B,C,E = map(sym, range(29,41,3))
    return R,P,Q,T,U,W,A,B,C,E


def entry(data, i, j, a, b):
    """Blocks of the two integral matrices M and H."""
    _,P,Q,T,U,W,A,B,C,E = data
    if j < i:
        return entry(data, j, i, b, a)
    x, u = divmod(a, 2)
    y, v = divmod(b, 2)
    if i == j:
        if i < 2:
            m = (P,Q)[x ^ i][u][v] if x == y else 0
        else:
            m = (T,U)[x ^ y][u][v]*(-1)**((i-2)*(x^y))
        return m, 0
    if j == 1:
        return 0, (A,B)[x][u][v] if x != y else 0
    if i == 2:
        return 0, (C,E)[x ^ y][u][v]*(-1)**x
    return W[a ^ (2*i)][b ^ (2*i)] * (-1)**((j-2)*(i+x+y)), 0


def large(data, t, lam, slack):
    # Scale 4 D times a common denominator of t and lambda.
    if lam is None:
        lam = (2-t-t*t)/4
    denom = math.lcm(t.denominator, lam.denominator)
    t0, l0 = int(t*denom), int(lam*denom)

    def side(i, j, a, b):
        m, h = entry(data, i, j, a, b)
        return 2*denom*(h-m)-l0*D*V[i][a]*V[j][b]
    def coeff(i, a, b, j, u, v):
        w = (b == v)*side(i,j,a,u) + (a == u)*side(i,j,b,v)
        if a == u and b == v:
            if i == j:
                w += 4*(D-slack)*denom
            elif (i//2) != (j//2):
                w -= 4*D*t0*sum(x*y for x,y in zip(V[i], V[j]))
        return w
    keys = list(product(I,repeat=3))
    return [[coeff(*p,*q) for q in keys] for p in keys]


def apply(s):
    return [s[0]*s[0], 2*s[0]*s[1], s[1]*s[1]]


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def small(data, k, n, slack):
    R = data[0]
    # z=p/q, p=k+(k+1)y, q=n(1+y), y>=0.
    p,q = [k,k+1], [n,n]
    u,v = apply(q), apply(p)
    x = [a+b for a,b in zip(u,v)]
    c = [a-b for a,b in zip(u,v)]
    s = [2*z for z in mul(p,q)]
    dd, cc, ss, cs = mul(x,x), mul(x,c), mul(x,s), mul(c,s)
    def at(i,a,j,b):
        m,_ = entry(data,i,j,a,b)
        if i == j:
            return [(m-slack*(a==b))*r for r in dd]
        if i//2 == j//2:
            return [R*(a==b)*r for r in cs]
        return [m*(-1 if i%2 and j%2 else 1)*r
                for r in (ss if (i+j)%2 else cc)]
    keys = list(product(I,repeat=2))
    z = [[at(*l,*r) for r in keys] for l in keys]
    return [[[a[j] for a in line] for line in z] for j in range(5)]


def definite(h):
    """Sylvester's criterion by fraction-free elimination."""
    assert all(len(r)==len(h) for r in h)
    assert all(h[i][j]==h[j][i] and type(h[i][j]) is int
               for i in range(len(h)) for j in range(i+1))
    a = [r[:] for r in h]
    prev = 1
    for k in range(len(a)):
        d = a[k][k]
        if d <= 0:
            return k
        for i in range(k+1,len(a)):
            for j in range(k+1,i+1):
                a[i][j], r = divmod(d*a[i][j]-a[i][k]*a[j][k], prev)
                assert not r
        prev = d
    return len(h)


def verify(data, case, n):
    t, lam, slack = CASES[case]
    L = definite(large(data, t, lam, slack))
    assert L == 64, (case, L)
    for i in range(n):
        for j,z in enumerate(small(data, i, n, slack)):
            k = definite(z)
            if k != 16:
                return i,j,k
    print(case, n, 'subintervals,', 64+80*n,
          'positive leading minors, two margins', slack, '/', D)


def main():
    inp = json.loads(DATA.read_text())
    assert set(inp)==set(CASES)
    for case in CASES:
        data = decode(inp[case])
        n = {"mid": 8, "edge": 16, "cut": 32}[case]
        bad = verify(data, case, n)
        assert bad is None, (case, bad)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main()
