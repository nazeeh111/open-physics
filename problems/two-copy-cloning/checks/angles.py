"""Exact pairwise prices for the two-copy cloning game with separated angles.

Use Python 3.11 or later with assertions enabled. No external libraries.
The verifier operates in Q[s]/(s^3-2s^2-17s+2) and checks the whole
closed interval of nontrivial cosines by Bernstein coefficients.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, prod


if not __debug__:
    raise SystemExit("Use Python without -O")


class Cubic:
    def __init__(self, a=0, b=0, c=0):
        self.c = tuple(map(Q, (a, b, c)))

    def __add__(self, x):
        return Cubic(*(i+j for i, j in zip(self.c, num(x).c)))

    __radd__ = __add__

    def __neg__(self):
        return Cubic(*(-v for v in self.c))

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        v = [Q(0)]*5
        for i, a in enumerate(self.c):
            for j, b in enumerate(num(x).c):
                v[i+j] += a*b
        for k in (4, 3):
            v[k-1] += 2*v[k]
            v[k-2] += 17*v[k]
            v[k-3] -= 2*v[k]
        return Cubic(*v[:3])

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * (1/Q(n))

    def sign(self):
        if self.c == (0, 0, 0):
            return 0
        low = sum(min(a*lo**i, a*hi**i) for i, a in enumerate(self.c))
        high = sum(max(a*lo**i, a*hi**i) for i, a in enumerate(self.c))
        assert low > 0 or high < 0, (self.c, low, high)
        return 1 if low > 0 else -1


def num(x):
    return x if isinstance(x, Cubic) else Cubic(x)


def f(x):
    return x**3 - 2*x**2 - 17*x + 2


lo = Q(51970424992900874862342952, 10**25)
hi = lo + Q(1, 10**25)
s = Cubic(0, 1)
M, t = s/4, 17 + 2*s - s*s
w, h = (s-1-t)/4, (s-1)/4
eta = num(Q(1, 50000))
bits = (0, 1)
labels = tuple(product(bits, repeat=2))


def q(x):
    return num(Q(x, 10**6))


def table(*items):
    return [x if isinstance(x, Cubic) else q(x) for x in items]


Y = table(76926, 125755)
z = q(290641)
p = [w + (1-M)/2 - Y[0], (M-t)/2 + Y[1], M/2, q(-363399)]
lam = table(990000, 765559)
E = table(w-Y[0], 1027869, 1398506, 1232568,
          760292, 1200658, 1052234, w+Y[1],
          878708, 1231767, 1875421, 1369893,
          1334838, 1376065, 1666038, 1232537)
F = table(h+z, 1352110, 1115630, 1027031,
          1173683, 735238, 1179691, h-z,
          1337768, 1349032, 1277191, 1088215,
          689229, 658439, 733695, 658439)
R = table(1000000, 556681, 1796618, 1000000,
          556681, t, 1000000, 900000,
          1796618, 1000000, s/2, 1200000,
          1000000, 900000, 1200000, 1000000)
K = table(1000000, 1800000, 1800000, 1950000,
          580000, 1000000, 1000000, 1300000,
          580000, 1000000, 1000000, 1300000,
          720000, 870000, 870000, 1000000)
L = {(0, 1): table(1232507, 1000000, 1026970),
     (1, 0): table(388315, 445593, 347180)}
for j in bits:
    L[j, j] = [lam[j]*w - (1-2*j)*Y[j], lam[j], lam[j]*h+(1-2*j)*z]


def idx(a, b, c, d):
    return 8*a + 4*b + 2*c + d


def check2(a, b, d, tie=False):
    assert a.sign() == d.sign() == 1
    assert (a*d-b*b).sign() == (0 if tie else 1)


def local():
    assert 5 < lo < hi < 6 and f(lo) < 0 < f(hi)
    assert (t*s-2).sign() == (w*h-1).sign() == 0
    for a, b, c, d in product(bits, repeat=4):
        i = idx(a, b, c, d)
        assert R[i].sign() == K[i].sign() == 1
        assert (R[i]-R[idx(c, d, a, b)]).sign() == 0
        assert (K[i]-K[idx(b, a, d, c)]).sign() == 0
        assert (K[i]*K[idx(c, d, a, b)]-1).sign() >= 0
        assert (R[i]*R[idx(b, a, d, c)]-1).sign() >= 0
        g, u, v = L[b, c]
        check2(E[i]-g, 1-u, F[i]-v, a == 0 and b == c == d)
    for c, v in labels:
        a, b, d = L[c, v]
        check2(a+(1-2*c)*Y[v]-eta*w*w, b-eta*w, d-(1-2*c)*z-eta, c == v)
    print("Edges, 16 diagonal differences and 4 agreement blocks verified")


def determinant(tau, v, n):
    # Entries on different sign spaces have a suppressed sqrt(1-tau^2).
    # Each permutation in a leading principal minor switches spaces evenly.
    a, b, d = L[0, v]
    e, g, h1 = L[1, v]
    a, e = a-eta*w*w, e-eta*w*w
    b, g = b-eta*w, g-eta*w
    d, h1 = d-eta, h1-eta
    m = q(-175129) + q(-88434)*tau
    k = q(-93836)
    A = [[a+Y[v]*tau, Y[v], b, 0],
         [Y[v], e-Y[v]*tau, 0, g],
         [b, 0, d+m, k],
         [0, g, k, h1-m]]
    if n == 0:
        return z*z - m*m - (1-tau*tau)*k*k
    result = num(0)
    for perm in permutations(range(n)):
        swaps = sum(perm[i] > perm[j] for i in range(n) for j in range(i+1, n))
        count = sum((i ^ j) & 1 for i, j in enumerate(perm))
        assert count % 2 == 0
        term = prod(A[i][j] for i, j in enumerate(perm))
        result += (-1)**swaps * term * (1-tau*tau)**(count//2)
    return result


def bernstein(values):
    # At integer arguments 0,...,d the unique interpolating polynomial is
    # sum_j binom(x,j) Delta^j f(0). Convert to the interval [0,d].
    d = len(values)-1
    power = [num(0)]*(d+1)
    basis = [Q(1)]
    for j in range(d+1):
        for i, a in enumerate(basis):
            power[i] += values[0]*a
        values = [y-x for x, y in zip(values, values[1:])]
        basis = [(d*x-j*y)/(j+1) for x, y in zip([Q(0)]+basis, basis+[Q(0)])]
    return [sum(power[i]*Q(comb(k, i), comb(d, i)) for i in range(k+1))
            for k in range(d+1)]


def arc():
    counts = 0
    for n in range(5):
        for v in (bits if n else [0]):
            # Even crossing counts make the polynomial degree at most four.
            vals = [determinant(-1+Q(i, 16), v, n) for i in range(5)]
            bb = bernstein(vals)
            for k, b in enumerate(bb):
                assert b.sign() > 0, (n, v, k, b.c)
                counts += 1
    print(counts, "strict Bernstein coefficients on [-1, -3/4]")


def endpoints():
    ties = []
    for a, c in labels:
        for outcomes in product(labels, repeat=4):
            gap = s
            for (i, j), (b, d) in zip(labels, outcomes):
                if i == j == 0:
                    gap -= K[idx(a, c, b, d)]
                if i == a:
                    gap -= F[idx(a, j, b ^ i, c ^ j)] if j == d else z
                if j == c:
                    gap -= F[idx(c, i, d ^ j, a ^ i)] if i == b else z
            assert gap.sign() == 0 or (gap-eta).sign() >= 0, (a, c, outcomes)
            if gap.sign() == 0:
                ties.append((a, c, outcomes))
    assert ties == [(0, 0, ((0, 0), (1, 1), (1, 1), x)) for x in labels]
    print("1024 endpoint assignments verified, four ties")


def mixed():
    def one(a, b):
        A, C, U = a >> 2, (a >> 1) & 1, a & 1
        B, D, V = b >> 2, (b >> 1) & 1, b & 1
        y = (1-2*C)*p[2*A + (C ^ U)]
        if not B:
            y -= E[idx(A, C, V, U)] if not D else (1-2*C)*Y[1-V]
        return y
    ties = []
    for a, b in product(range(8), repeat=2):
        gap = M + one(a, b) + one(b, a)
        if (a | b) % 2 == 0:
            gap -= R[4*(a >> 1) + (b >> 1)]
        assert gap.sign() == 0 or (gap-eta).sign() >= 0, (a, b, gap.c)
        if gap.sign() == 0:
            ties.append((a, b))
    assert ties == [(0, 0), (1, 3), (2, 2), (3, 1), (4, 4), (7, 7)]
    print("64 ordered mixed inequalities verified, six ties")


if __name__ == "__main__":
    local()
    arc()
    endpoints()
    mixed()
