"""Independent finite algebra controls for the signed gas and rectangular collar."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random


def conv(x, y):
    out = [F(0)] * len(x)
    for S in range(len(x)):
        A = S
        while True:
            out[S] += x[A]*y[S ^ A]
            if not A:
                break
            A = (A-1) & S
    return out


def series(x, log):
    one = [F(1)] + [F(0)]*(len(x)-1)
    inc = x[:]
    assert inc[0] == int(log)
    inc[0] = F(0)
    out = [F(0)] * len(x) if log else one[:]
    term = one[:]
    for k in range(1, len(x).bit_length()):
        term = conv(term, inc)
        a = F((-1)**(k-1), k) if log else F(1, factorial(k))
        out = [v + a*w for v, w in zip(out, term)]
    return out


def signed(n, rng):
    g = [[F(1)] + [F(rng.randrange(1, 100), 50) for _ in range(2**n - 1)]
         for _ in range(4)]
    p, q = [[u*v for u,v in zip(x,y)] for x,y in (g[:2], g[2:])]
    delta = [u-v for u,v in zip(series(p, True),series(q, True))]
    assert conv(series(delta, False),q) == p
    assert conv(series([-i for i in delta],False),p) == q
    removal = max(t[S ^ (1<<i)]/t[S]
                  for t in g for S in range(1,2**n) for i in range(n) if S >> i & 1)
    removal = max(1, removal)
    weights = [abs(a) * removal**(2*i.bit_count()) for i,a in enumerate(delta)]
    bound = sum(series(weights, False))
    assert max(p[-1]/q[-1],q[-1]/p[-1]) <= bound


def cells(d):
    return [e for e in product((-1,0,1),repeat=4) if e.count(-1)==d]


def coboundary(d):
    rows = []
    for face in cells(d+1):
        row = [0]*len(cells(d))
        sign = 1
        for axis,z in enumerate(face):
            if z!=-1:
                continue
            for endpoint in (0,1):
                sub = face[:axis]+(endpoint,)+face[axis+1:]
                row[cells(d).index(sub)] = sign*(2*endpoint-1)
            sign *= -1
        rows.append(row)
    return rows


def rank(M,p):
    pivots = {}
    for row in M:
        r = [v%p for v in row]
        for j in range(len(row)):
            if not r[j]:
                continue
            if j not in pivots:
                pivots[j] = [(v*pow(r[j],-1,p))%p for v in r]
                break
            r = [(u-r[j]*v)%p for u,v in zip(r,pivots[j])]
    return len(pivots)


if __name__ == "__main__":
    rng = Random(913773)
    for n in range(1,6):
        for _ in range(16):
            signed(n, rng)
    c1, c2 = coboundary(1),coboundary(2)
    assert all(sum(u*v for u,v in zip(row,col)) == 0 for row in c2 for col in zip(*c1))
    for p in (2,3,5,7,11):
        assert rank(c1,p) + rank(c2,p) == len(cells(2))
        assert rank(c2,p) == len(cells(3))-1
    print("80 signed comparisons, 5 cubical H^2 and H^3 rank controls passed")
