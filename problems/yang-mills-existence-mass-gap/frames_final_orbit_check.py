"""Exact finite tests of radii, seed supports and scale localization."""
from fractions import Fraction as Q
from itertools import product

def d(x, y, H):
    return max(min((a-b) % H, (b-a) % H) for a, b in zip(x, y))


def radial_checks():
    checks = 0
    for H in (128, 257, 513, 1025):
        sources = [((1, H-1, 2), Q(1, 2)), ((H-2, 1, H-3), Q(1, 10)),
                   ((8, 6, 3), Q(1, 9)), ((3, 2, 5), Q(1, 7))]
        def radius(x):
            return max((r for r in range(1, H//64+1)
                        if r*sum(e for y, e in sources if d(x, y, H) <= r) <= 1),
                       default=1)
        values = {}
        for x in product(range(-4, 6), repeat=3):
            for s in ((1, -1, 0), (-1, -1, 1), (1, 0, 0)):
                y = tuple((a+b) % H for a, b in zip(x, s))
                x = tuple(a % H for a in x)
                for p in (x, y):
                    if p not in values:
                        values[p] = radius(p)
                assert abs(values[x]-values[y]) <= 1
                checks += 1
    return checks


def digital():
    checks, wrong = 0, 0
    for l in range(1, 24):
        for z in range(1-l, l+1):
            prev = [None, None]
            for j in range(l+1):
                x, y = (j*z)//l, 1+(j*(z-1))//l
                assert y-x in (0, 1)
                if j:
                    assert max(abs(x-prev[0]), abs(y-prev[1])) <= 1
                prev[:] = [x, y]
                assert j != l or x == y == z
                wrong += (1+j*z//l != z and j == l)
                checks += 1
    return checks, wrong


def scales():
    checks = 0
    for H in (257, 513, 1024):
        scales = []
        r = Q(H, 8)
        while r >= 1:
            scales.append(r)
            r /= 2
        for q, m in product(range(1, 121), (1, 6, 24, 128, H)):
            L = Q(q, H)
            total = sum(s*min(L, 1/s)**2 for s in scales)
            assert total <= 4*L
            coarse = sum(1/s for s in scales if s >= Q(m, 16))
            assert coarse <= Q(32, m)
            bad = sum(1/s for s in scales if s*L >= Q(1, 2))
            assert bad <= 4*L
            checks += 1
    return checks


def tails():
    checks = 0
    for R in range(1, 45):
        for k in range(R+6, R+11):
            for p in (2, 4):
                assert Q(3*p,2) < k-R+1
                checks += 1
    return checks


if __name__ == "__main__":
    print("Lipschitz radius checks:", radial_checks())
    print("digital checks, incorrect shared increments:", *digital())
    print("scale sums, polar exponents:", scales(), tails())
