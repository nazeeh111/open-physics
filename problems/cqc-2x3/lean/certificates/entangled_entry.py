"""Regression on one or two adjacent unrestricted rectangles, including their edges.

Test the entropy conclusions on pure states, entangled mixtures of ranks
four and six, and products. All interval endpoints are rational.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from disk_sample import Box, as_box, require
from fixed_means import bases, log_two

SCALE = 1 << 114
LN2 = Box(*log_two())


def ceildiv(a, b):
    return -((-a)//b)


def root(a):
    require(a >= 0, "negative radicand")
    k = isqrt((a.numerator*SCALE**2)//a.denominator)
    lo = F(k, SCALE)
    hi = lo if lo*lo == a else F(k+1, SCALE)
    require(lo*lo <= a <= hi*hi, "square root")
    return Box(lo, hi)


@lru_cache(None)
def neglog(x):
    require(0 < x <= 1, "logarithm domain")
    e = 0
    while x < 1:
        x *= 2
        e += 1
    q = (x-1)/(x+1)
    require(0 <= q <= F(1, 3), "logarithm reduction")
    l = a = q.numerator*SCALE//q.denominator
    h = b = ceildiv(q.numerator*SCALE, q.denominator)
    lower = upper = 0
    n = 32
    for i in range(n):
        lower += 2*a//(2*i+1)
        upper += ceildiv(2*b, 2*i+1)
        a = a*l*l//(SCALE**2)
        b = ceildiv(b*h*h, SCALE**2)
    # 2/(1-q^2) <= 9/4. The current power is q^(2n+1).
    upper += ceildiv(9*b, 4*(2*n+1))
    return e*LN2-Box(F(lower, SCALE), F(upper, SCALE))


def covers(v, q):
    return v.l <= q <= v.h


def reciprocal(v):
    require(v.l > 0, "positive denominator")
    return Box(1/v.h, 1/v.l)


def entropy(values):
    total = Box(0)
    mass = Box(0)
    for x in map(as_box, values):
        mass += x
        if x.l == x.h == 0:
            continue
        require(0 < x.l <= x.h <= 1, "uncertain support")
        total += x*Box(neglog(x.h).l, neglog(x.l).h)
    require(covers(mass, 1), "normalization")
    return total


def measurement(rows, mean):
    a = [sum(row, Box(0)) for row in rows]
    require(covers(a[0]-a[1], mean), "qubit readout")
    var = Box(-mean*mean)
    columns = []
    for u, v in zip(*rows, strict=True):
        w = u+v
        columns.append(w)
        if w.l == w.h == 0:
            require(u.l == u.h == v.l == v.h == 0, "empty flag")
        else:
            var += (u-v).square()*reciprocal(w)
    return entropy(a)+entropy(columns)-entropy(rows[0]+rows[1]), var


def example(x, z, m, t):
    require(m in (2, 3) and 0 <= t <= 1, "mixture")
    y = F(1, 4)
    d = (1+z)/2
    b2 = (x*x+y*y)/(4*d)
    c2 = 1-d-b2
    require(d > 0 and c2 > 0 and d+b2+c2 == 1, "pure amplitudes")
    r2 = x*x+y*y+z*z
    det = d*c2
    require(4*det == 1-r2 > 0, "marginal determinant")
    p = (1+root(r2))*F(1, 2)
    a = [p, 1-p]
    b = [(1-t)*v+t/m for v in a]+[Box(t/3 if m == 3 else 0)]
    if t == 0:
        joint = [Box(1)]+[Box(0)]*5
    else:
        k = 1-t+t/m
        gap = root(k*k*r2+4*(1-t)**2*det)
        require(det*(k*k-(1-t)**2) > 0, "Schmidt block")
        joint = [(k+gap)*F(1, 2), (k-gap)*F(1, 2)]
        joint += [(t/m)*v for v in a]*(m-1)+[Box(0)]*(6-2*m)
    rank = sum(v.l > 0 for v in joint)
    require(rank == (2*m if t else 1) and len(joint) == 6, "rank")
    if t == F(1, 2):
        require(det*((t/m)**2-(1-t)**2) < 0, "partial transpose")

    # Coefficient matrix [[sqrt(d),0,0],[(x+i*y)/(2*sqrt(d)),sqrt(c2),0]].
    # Q uses Hadamard and computational bases. R uses computational and Fourier.
    q = []
    for sign in (1, -1):
        pure = [(d+b2+sign*x)/2, c2/2, F(0)]
        q.append([Box((1-t)*v + (t*(1+sign*x)/(2*m) if j < m else 0))
                  for j, v in enumerate(pure)])
    shift = (1-t)*root(c2/d)
    phase = [Box(x), (-x-y*root(F(3)))*F(1, 2), (-x+y*root(F(3)))*F(1, 2)]
    r = [[Box(d/3)]*3, [(1-d+shift*v)*F(1, 3) for v in phase]]
    iq, vq = measurement(q, x)
    ir, vr = measurement(r, z)
    g = entropy(a)+entropy(b)-entropy(joint)-iq-ir
    reserve = z*z*vq+x*x*vr
    bits = g*reciprocal(LN2)
    require(bits.h-bits.l < F(1, 10**22), "wide entropy interval")
    if t == 1:
        require(covers(g, 0) and covers(reserve, 0), "product")
    else:
        original = abs(x) <= F(1, 100) and F(59, 160) <= abs(z) <= F(3, 8)
        require(bits.l > (F(37, 100) if original else F(9, 25)), "strict entropy bound")
        if x:
            require(iq.l > 0 and ir.l > 0 and g.l > reserve.h/400000000 > 0, "variance bound")
    return rank, bits, joint, q, r


def cases():
    for z0 in [F(59, 160), F(3, 8), F(119, 320)]:
        values = [F(0), F(1, 100), F(-1, 100)] if z0 != F(119, 320) else [F(1, 200), F(-1, 200)]
        for z in (z0, -z0):
            for x in values:
                for m, t in [(2, F(0)), (2, F(1, 2)), (3, F(1, 2)), (2, F(1)), (3, F(1))]:
                    yield x, z, m, t


def adjacent_cases():
    # Include both signs without double-counting the common edge or the sign of zero.
    group = set(cases())
    for a in (F(0), F(1, 100), F(1, 50), F(1, 25)):
        for b in (F(3, 8), F(31, 80), F(2, 5)):
            for x in {a, -a}:
                for z in (b, -b):
                    for m, t in [(2, F(0)), (2, F(1, 2)), (3, F(1, 2)), (2, F(1)), (3, F(1))]:
                        group.add((x, z, m, t))
    return sorted(group)


def check(tiles, both=False):
    sys.path.insert(0, str(tiles.parent))
    from grams import read_file
    bases()
    source = read_file(tiles/"U01.gz")["rectangles"]
    box = source[0][0]
    require(box == [0, 1000000, 36875000, 37500000], "wrong rectangle")
    rectangles = [box]
    if both:
        require(source[10][0] == [0, 4000000, 37500000, 40000000], "eleventh rectangle")
        rectangles.append(source[10][0])
    counts = {}
    for x, z, m, t in (adjacent_cases() if both else cases()):
        require(any(a <= abs(x)*10**8 <= b and u <= abs(z)*10**8 <= v
                    for a, b, u, v in rectangles), "rectangle")
        rank, *_ = example(x, z, m, t)
        counts[t, rank] = counts.get((t, rank), 0)+1
    n = 52 if both else 16
    require(sorted(counts.values()) == [n]*5, "case count")
    gap = "9/25" if both else "37/100"
    print(f"Checked {n} pure states, {2*n} entangled mixtures and {2*n} products.")
    print(f"The entangled mixtures have ranks four and six and gaps above {gap} bit.")
    print("Checked both signed means, the two MUB pairs, zero eigenvalues and empty columns.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tiles", type=Path)
    parser.add_argument("--both", action="store_true", help="include the adjacent rectangle")
    args = parser.parse_args()
    check(args.tiles.resolve(), args.both)
