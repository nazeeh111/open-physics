"""Certify two planar Newtonian relative equilibria with positive masses.

The root search uses Decimal. Only the integer interval proof in certify()
establishes a zero. Run without arguments to verify the shipped points,
or --search to find them from the limiting sites and verify the result.
All positions use a primary-relative frame with unit angular speed and G=1.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import isqrt
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**78
RADIUS = Q(1, 10**31)


class Box:
    """Endpoints in units of 10^-78. Each operation rounds outwards."""
    __slots__ = ("l", "r")

    def __init__(self, l, r):
        assert l <= r and type(l) is int and type(r) is int
        self.l = l
        self.r = r

    @staticmethod
    def point(x):
        a = Q(x)*SCALE
        return Box(a//1, -((-a)//1))

    def __neg__(self):
        return Box(-self.r, -self.l)

    def __add__(self, b):
        return Box(self.l+b.l, self.r+b.r)

    def __sub__(self, b):
        return self+(-b)

    def __mul__(self, b):
        c = self.l*b.l, self.l*b.r, self.r*b.l, self.r*b.r
        return Box(min(c)//SCALE, -((-max(c))//SCALE))

    def __truediv__(self, b):
        assert b.l > 0
        return self*Box(SCALE**2//b.r, -((-SCALE**2)//b.l))

    def sqrt(self):
        assert self.l > 0
        return Box(isqrt(self.l*SCALE), isqrt(self.r*SCALE)+1)

    def abs_bound(self):
        return Q(max(abs(self.l), abs(self.r)), SCALE)


def vectors(X, zero):
    return [(zero, zero), (X[0], zero)] + list(zip(X[1::2], X[2::2]))


def variables(n):
    return [(i, a) for i in range(1, n) for a in range(2) if (i, a) != (1, 1)]


def evaluate(X, masses, conv):
    """Rotating force difference from body 0 and its derivative.

    Both scalar classes implement the same real field operations used here.
    """
    zero, one, three = map(conv, (0, 1, 3))
    m = list(map(conv, masses))
    q = vectors(X, zero)
    slot = variables(len(m))
    assert len(slot) == len(X) and len(q) == len(m)
    acc = [[zero, zero] for _ in q]
    jac = [[[zero for _ in X] for _ in range(2)] for _ in q]
    lengths = []
    for i in range(1, len(m)):
        for j in range(i):
            d = [q[i][l]-q[j][l] for l in range(2)]
            d2 = d[0]*d[0]+d[1]*d[1]
            r = d2.sqrt()
            lengths.append(r)
            h = one/(r*d2)
            for a in range(2):
                F = d[a]*h
                acc[i][a] = acc[i][a]-m[j]*F
                acc[j][a] = acc[j][a]+m[i]*F
                for e, (k, b) in enumerate(slot):
                    if k != i and k != j:
                        continue
                    T = h*((one if a == b else zero)-three*d[a]*d[b]/d2)
                    if k == j:
                        T = -T
                    jac[i][a][e] = jac[i][a][e]-m[j]*T
                    jac[j][a][e] = jac[j][a][e]+m[i]*T
    f = [q[i][a]+acc[i][a]-acc[0][a] for i, a in slot]
    J = [[(one if e == b else zero)+jac[i][a][b]-jac[0][a][b]
          for b in range(len(X))] for e, (i, a) in enumerate(slot)]
    return f, J, lengths


def inverse(mat, conv):
    """Gauss-Jordan elimination for a point matrix (Decimal or Fraction)."""
    n = len(mat)
    R = [r+[conv(int(i == j)) for j in range(n)] for i, r in enumerate(mat)]
    for k in range(n):
        pivot = max(range(k, n), key=lambda i: abs(R[i][k]))
        R[k], R[pivot] = R[pivot], R[k]
        assert R[k][k] != 0
        R[k] = [x/R[k][k] for x in R[k]]
        for i in range(n):
            if i != k:
                R[i] = [x-R[i][k]*y for x, y in zip(R[i], R[k])]
    return [r[n:] for r in R]


def search(masses):
    with localcontext() as ctx:
        ctx.prec = 78
        # A convenient scale for the equal primaries is total primary mass one.
        half = D("0.5")
        y = D(3).sqrt()/2
        e = D("1.19840614")
        if len(masses) == 7:
            q = [D(1), half, D(0), half+e, D(0), half-e, D(0),
                 half, y, half, -y]
        else:
            assert len(masses) == 5
            q = [D(1), D(-1), D(0), half, y, half, -y]
        for _ in range(24):
            f, J, _ = evaluate(q, masses, D)
            if max(map(abs, f)) < D("1e-65"):
                return [format(x, ".52f") for x in q]
            M = inverse(J, D)
            q = [x-sum(a*b for a, b in zip(row, f)) for x, row in zip(q, M)]
        raise ValueError("Newton search failed")


def examples():
    return {
        "binary": ["0.5", "0.5"]+["5e-"+str(1+2*j) for j in range(1, 6)],
        "primary": ["1", "0.01", "0.0001", "0.000001", "0.00000001"],
    }


def certify(name, data):
    masses = examples()[name]
    assert len(data) == 2*len(masses)-3 and all(isinstance(x, str) for x in data)
    center = list(map(Box.point, data))
    assert all(x.r == x.l for x in center)
    t = RADIUS*SCALE
    assert t.denominator == 1
    box = [x+Box(-int(t), int(t)) for x in center]
    f, J0, _ = evaluate(center, masses, Box.point)
    _, J, lengths = evaluate(box, masses, Box.point)
    # Any point preconditioner suffices. Use the inverse of a midpoint matrix.
    mid = [[Q(x.l+x.r, 2*SCALE) for x in row] for row in J0]
    M = [[Box.point(v) for v in row] for row in inverse(mid, Q)]
    assert len(lengths) == len(masses)*(len(masses)-1)//2

    def dot(row, col):
        return sum((a*b for a, b in zip(row, col)), Box.point(0))

    offset = max(dot(row, f).abs_bound() for row in M)
    slope = max(sum((Box.point(int(i == j))-dot(row, col)).abs_bound()
                    for j, col in enumerate(zip(*J))) for i, row in enumerate(M))
    assert slope < Q(1, 2) and offset < RADIUS/4
    low, high = min(r.l for r in lengths), max(r.r for r in lengths)
    assert low > 0 and 1000*high < (4752 if name == "binary" else 2006)*low
    # The missing transverse equation follows by torque if this factor
    # (the first barycentric x coordinate of satellite 1) is nonzero.
    q = vectors(box, Box.point(0))
    mx = sum((Box.point(w)*p[0] for w, p in zip(masses, q)), Box.point(0))
    x1 = q[1][0]-mx/Box.point(sum(map(Q, masses)))
    assert x1.l > 0
    assert offset < Q(1, 10**44) and slope < Q(1, 10**20)
    print(name, "PASS dimension", len(data), "offset < 1e-44, slope < 1e-20")
    print("  all lengths inside",
          Q(low*100000//SCALE, 100000), Q(-((-high*100000)//SCALE), 100000))
    print("  max/min below", Q(-((-high*1000)//low), 1000))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    path = HERE/"sites.json"
    records = ({name: search(m) for name, m in examples().items()}
               if args.search else json.loads(path.read_text()))
    assert records.keys() == examples().keys()
    for name in examples():
        certify(name, records[name])
    if args.search:
        content = json.dumps(records, indent=2)+"\n"
        if path.exists():
            assert path.read_text() == content
            print("Regenerated both centers exactly")
        else:
            print(content, end="")


if __name__ == "__main__":
    main()
