"""Exact upper certificates for one unrestricted mixed response.

Requires Python 3.10 or later and only the standard library. Run check.py
from any directory. Table parsing, cubic arithmetic, the three kernel
vectors and all leading minors are checked without floating point.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path

# File names, digests and weights (q, r, h) on the three squared norms.
TABLES = {
    "total": (
        "7389dda8d833987f26b94ae85738335de913670bbceddc0033dcca6ac07d05d3",
        F(81, 800),
        F(1, 18),
        F(1, 18),
    ),
    "split": (
        "396f1f0a309b028633bddb8000292f3b07b6094488f3ee1b711171dc32350837",
        F(19, 160),
        F(1, 360),
        F(9, 125),
    ),
}
bits = range(2)
lab = range(4)
cells = list(product(bits, repeat=2))
chosen = [(a, i) for a in lab for i in bits if a != 2 or i == 0]


def check(stmt, why):
    if not stmt:
        raise ArithmeticError(why)


def pos(a, i):
    return chosen.index((a, 0 if a == 2 else i))


def w(i, a):
    return [4 * i, 4 * i + 3, 5 - 3 * i, 5 * i + 1][a]


def rev(k):
    return 4 * ((k >> 1) & 1) + 2 * (k >> 2) + (k & 1)


def addr(i, j, k, l):
    return 128 * i + 64 * j + 8 * k + l


def sw(z):
    i, j, k, l = z // 128, z // 64 % 2, z // 8 % 8, z % 8
    return addr(j, i, l, k)


swap = [(r % 7) * 7 + r // 7 for r in range(49)] + [49 + sw(z) for z in range(256)]
phi = [4 * a + b for a, i in chosen for b, j in chosen] + list(range(16, 272))


def grp(k):
    return k if k in (w(1, 0), w(0, 1), w(1, 3)) else 0


group = [(grp(w(i, a)), grp(w(j, b))) for a, i in chosen for b, j in chosen]
group += [(grp(z // 8 % 8), grp(z % 8)) for z in range(256)]


def orbit(i, j):
    return {(i, j), (j, i), (swap[i], swap[j]), (swap[j], swap[i])}


def atom(key):
    """Generate both symmetric entries with the multiplicities in the paper."""
    kind, a, b, c = key
    if kind == 0:
        check(
            a == 0
            and 0 <= b <= c < 305
            and (b, c) == min(orbit(b, c))
            and group[b] == group[c],
            "bad transfer",
        )
        for r, u in sorted(orbit(b, c)):
            yield (0, phi[r], phi[u]), 1
            yield (1, r, u), -1
    elif kind == 1:
        check(a in (0, 1, 3) and 0 <= c <= b < 7, "bad split")
        for i in bits:
            p = pos(a, i) * 7
            for r, u in sorted({(p + b, p + c), (p + c, p + b)}):
                yield (1, r, u), (-1) ** i
                yield (1, swap[r], swap[u]), (-1) ** i
    else:
        check(a == 0 and kind in (2, 3) and 0 <= b < 16 and b <= c < 32, "bad price")
        n = (16, 49)[kind - 2]
        for r, u in sorted({(b, c), (c, b)}):
            for h in bits if c < 16 else (0,):
                for k in range(8):
                    i, j = 8 * r + k + 128 * h, 8 * u + k + 128 * h
                    yield (kind - 2, n + i, n + j), (-1) ** h
                    yield (kind - 2, n + sw(i), n + sw(j)), (-1) ** h


# t^3=17t^2+4t-4.  s=2/t=(4+17t-t^2)/2, g=(s-1-t)/4.
class C:
    """An element of Q[t] modulo t^3 - 17t^2 - 4t + 4."""

    __slots__ = ("v",)

    def __init__(self, a=0, b=0, c=0):
        self.v = (F(a), F(b), F(c))

    def __bool__(self):
        return any(self.v)

    def __repr__(self):
        return repr(self.v)

    def __neg__(self):
        return C(*(-x for x in self.v))

    def __add__(self, y):
        if not isinstance(y, C):
            y = C(y)
        return C(*(a + b for a, b in zip(self.v, y.v)))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, C):
            return C(*(x * y for x in self.v))
        a, b, c = self.v
        d, e, f = y.v
        v = c * f
        u = b * f + c * e + 17 * v
        return C(
            a * d - 4 * u,
            a * e + b * d + 4 * u - 4 * v,
            a * f + b * e + c * d + 17 * u + 4 * v,
        )

    __rmul__ = __mul__

    def at(self, h):
        a, b, c = self.v
        return (c * h + b) * h + a


zero = C()
one = C(1)
t = C(0, 1)
s = C(2, F(17, 2), F(-1, 2))
g = (s - 1 - t) * F(1, 4)


def add(d, i, u):
    if u:
        x = d.get(i, zero) + u
        if x:
            d[i] = x
        elif i in d:
            del d[i]


def base():
    """The overlap before rotations and the endpoint terms after them."""
    H = {}
    A = [[] for _ in range(16)]
    B = [[] for _ in range(16)]
    for i, j in cells:
        for a, b in product(lab, repeat=2):
            x = 4 * a + b
            z = addr(i, j, w(i, a), w(j, b))
            add(H, (0, x, 16 + z), -one)
            add(H, (0, 16 + z, x), -one)
            r = 7 * pos(a, i) + pos(b, j)
            add(H, (1, r, r), s * F(1, 4))
            if w(i, a) // 2 == 2 * i + j:
                A[8 * (w(i, a) % 2) + w(j, b)].append(r)
            if w(j, b) // 2 == 2 * j + i:
                B[8 * (w(j, b) % 2) + w(i, a)].append(r)
        for k, l in product(range(8), repeat=2):
            r = 49 + addr(i, j, k, l)
            add(H, (1, r, r), s * F(1, 4))
            if k // 2 == 2 * i + j:
                A[8 * (k % 2) + l].append(r)
            if l // 2 == 2 * j + i:
                B[8 * (l % 2) + k].append(r)
    for cols in A + B:
        for u, v in product(cols, repeat=2):
            add(H, (1, u, v), g * F(-1, 4))
    return H


def vector():
    """The remaining prospective null vector in each coordinate system."""
    v = [zero] * 272
    for a, val in enumerate((one, one, t)):
        v[a * 5] = val
        for i, j in cells:
            v[16 + addr(i, j, rev(w(j, a)), rev(w(i, a)))] = val
    return (v, [v[k] for k in phi])


V = vector()


def null(key):
    b, i, j = key
    if V[b][j]:
        yield (b, i, 0), V[b][j]
    x = j - (49 if b else 16)
    if x == addr(0, 1, 4, 3):
        yield (b, i, 1), one
    if x == addr(1, 0, 3, 4):
        yield (b, i, 2), one


# p is one tested mixed answer and z the other. A coordinate
# 128*i+64*j+8*k+l stores the referee bits i,j and physical words k,l.
def penalty(H, q, rho, outside_weight):
    """Subtract the three costs of displacing the fourth label from frame 1."""
    beta = F(6, 5)
    P = {}
    A = [{} for _ in range(16)]
    B = [{} for _ in range(16)]
    for i, j in cells:
        for a, b in product(lab, repeat=2):
            h = addr(i, j, w(i, a), w(j, b))
            P[h] = 7 * pos(a, i) + pos(b, j)
        for k, l in product(range(8), repeat=2):
            h = addr(i, j, k, l)
            for c in [49 + h, P[h]] if h in P else [49 + h]:
                if k // 2 == 2 * i + j:
                    add(A[(k % 2) * 8 + l], c, one)
                if l // 2 == 2 * j + i:
                    add(B[(l % 2) * 8 + k], c, one)
    counts = [0, 0]
    for i, j in cells:
        free = {1, 6}
        ok1 = free | {w(i, a) for a in range(3)}
        ok2 = free | {w(j, a) for a in range(3)}
        for k, l in product(sorted(ok1), sorted(ok2)):
            if k not in free and l not in free:
                continue
            r = addr(i, j, k, l)
            y = {49 + r: one}
            if k // 2 == 2 * i + j:
                for c, value in A[(k % 2) * 8 + l].items():
                    add(y, c, value * g * F(1, 4))
            if l // 2 == 2 * j + i:
                for c, value in B[(l % 2) * 8 + k].items():
                    add(y, c, value * g * F(1, 4))
            if r in P:
                counts[0] += 1
                add(y, P[r], C(-beta))
                add(H, (1, P[r], P[r]), C(-q))
                weight = rho
            else:
                counts[1] += 1
                weight = outside_weight
            for a, b in product(y, repeat=2):
                add(H, (1, a, b), y[a] * y[b] * (-weight))
    check(counts == [28, 36], "fourth label")
    return H


def matrix(c, weights):
    H = penalty(base(), *weights)
    for k, u in c.items():
        for h, a in atom(k):
            add(H, h, u * a)
    res = {}
    for k, val in H.items():
        b, i, j = k
        check(not (val - H.get((b, j, i), zero)), "symmetry")
        for h, a in null(k):
            add(res, h, a * val)
    check(not res, "kernel")
    return H


def load(name):
    v = {}
    data0 = Path(__file__).with_name(name + ".txt").read_bytes()
    check(sha256(data0).hexdigest() == TABLES[name][0], "input digest")
    data = data0.decode("ascii").splitlines()
    for line in data:
        k, a, b, c, x, y, z, d = map(int, line.split())
        key = (k, a, b, c)
        check(key not in v and d > 0, "duplicate or nonpositive denominator")
        v[key] = C(F(x, d), F(y, d), F(z, d))
    check(
        len(v) == 588
        and [sum(k[0] == j for k in v) for j in range(4)] == [484, 27, 41, 36],
        "coefficient counts",
    )
    return v


def poly(u):
    return u**3 - 17 * u**2 - 4 * u + 4


def lower(n=24):
    a, b = F(38, 100), F(39, 100)
    for _ in range(n * 4):
        c = (a + b) / 2
        if poly(c) > 0:
            a = c
        else:
            b = c
    check(0 < poly(a) and poly(b) < 0, "t bracket")
    return a, b


def integers(H):
    """Bound the rounding error in each row and subtract an extra margin."""
    lo, hi = lower()
    scale = 10**9
    eps = F(1, 100000)
    R = {}
    error = {}
    for k, coef in H.items():
        b, i, _ = k
        u = round(coef.at(lo) * scale)
        R[k] = u
        bound = (hi - lo) * (abs(coef.v[1]) + 2 * abs(coef.v[2])) + F(1, scale)
        error[b, i] = error.get((b, i), 0) + bound
    m = max(error.values())
    print("Nonzero entries", len(H))
    check(m < F(23, 10**9) < eps, "entry bound")
    for b, n in ((0, 272), (1, 305)):
        for i in range(n):
            R[b, i, i] = R.get((b, i, i), 0) - int(scale * eps)
    return R


def bareiss(A):
    """Check positivity with exact integer divisions, using the upper triangle."""
    n = len(A)
    prev = 1
    for k in range(n):
        p = A[k][k]
        check(p > 0, ("leading minor", k))
        for i in range(k + 1, n):
            for j in range(i, n):
                q, r = divmod(A[i][j] * p - A[k][i] * A[k][j], prev)
                check(not r, "integer division")
                A[i][j] = q
        prev = p
    return n


def checkpos(R):
    for b, n in ((0, 272), (1, 305)):
        off = 16 if b == 0 else 49
        left = set(range(n)) - {0, off + addr(0, 1, 4, 3), off + addr(1, 0, 3, 4)}
        sizes = []
        while left:
            done = set()
            front = {min(left)}
            while front:
                k = front.pop()
                done.add(k)
                left.remove(k)
                front.update(j for j in left if R.get((b, k, j), 0))
            ind = sorted(done)
            N = [[R.get((b, i, j), 0) for j in ind] for i in ind]
            sizes.append(bareiss(N))
        print(
            "Order", n, "positive pivots", sum(sizes), "largest component", max(sizes)
        )
        check(sum(sizes) == n - 3 and max(sizes) == 40, "coverage")


def constants():
    check(
        not (t * s - 2) and not (g * (s - 1) - 4) and not (s - 1 - t - 4 * g),
        "cubic identities",
    )
    a = F(5197, 1000)
    check(5 / (a - 1) < F(6, 5), "operator norm")
    check(F(3, 40) ** 2 * 18 == F(81, 800), "total budget")
    check(2 * F(9, 3200) == F(3, 40) ** 2, "leakage fraction")
    check((1 - F(1, 240)) ** 2 < 1 - F(9, 100) ** 2, "polar completion")
    check(F(360, 240**2) + F(125, 9) * F(9, 100) ** 2 == F(19, 160), "split budget")


def run():
    constants()
    for name, (_, q, r, h) in TABLES.items():
        print("Testing", name)
        c = load(name)
        checkpos(integers(matrix(c, (q, r, h))))
        # Corrupt one coefficient of each type in memory, after digest verification.
        for kind in range(4):
            key = (kind, 0, 0, 0)
            z = c.copy()
            z[key] += 100
            try:
                matrix(z, (q, r, h))
            except ArithmeticError as e:
                if str(e) != "kernel":
                    raise
            else:
                raise ArithmeticError(("accepted invalid coefficient", key))
        print("All four changes were rejected by the kernel test.")


if __name__ == "__main__":
    run()
