"""Exact check of the translation of three cost rows between scales."""

from fractions import Fraction as Q
from random import Random


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(*detail)


def prices(C, sstar, s, origin):
    """Rows indexed by normalized slopes 0, s, 1. Work with a limiting null vector."""
    k = len(C[0])
    h = Q(k * k // 4, k)
    A = [(1 - sstar) * x + sstar * y for x, y in zip(C[0], C[2])]
    B = C[1]
    w = list(map(max, A, B))
    W = sum(w)
    require(W <= h)
    rho = [1 - sstar, -1, sstar]
    Y = []
    for l, r in enumerate(rho):
        if r > 0:
            Y.append(A)
        elif r < 0:
            Y.append(B)
        else:
            Y.append([v - W / k for v in w])
    # All initial row sums are zero, so this is the slack construction including zero weights.
    target = [[y - v for y, v in zip(yl, cl)] for yl, cl in zip(Y, C)]
    correction = [(1 - s) * x - y + s * z for x, y, z in zip(*target)]
    target[1] = [t + e for t, e in zip(target[1], correction)]
    alpha = target[0]
    theta = [z - x for x, z in zip(alpha, target[2])]
    require(sum(theta) == sum(alpha) == 0)
    require(target[1] == [x + s * y for x, y in zip(alpha, theta)])
    require(max(map(abs, correction)) <= 4 * abs(s - sstar))
    p = [v - a + origin * t for v, a, t in zip(w, alpha, theta)]
    true = [
        max(u + (slope + origin) * t for slope, u in zip([0, s, 1], col))
        for col, t in zip(zip(*C), theta)
    ]
    require(sum(p) == W)
    require(all(u <= v + abs(e) for u, v, e in zip(true, p, correction)))
    return any(u > v + abs(e) for u, v, e in zip(true, w, correction))


def check():
    # Two-slot example with a nonzero constant and zero physical transfer.
    b = Q(1, 3)
    C0 = [0, 0]
    mid = [-b, b]
    alpha = [b, -b]
    Y = [alpha, C0, alpha]
    p = [v - a for v, a in zip(map(max, zip(*Y)), alpha)]
    require(p == list(map(max, zip(C0, mid, C0))) == [0, b])
    require(list(map(max, zip(*Y))) == [b, 0])

    rng = Random(103)
    count = miss = 0
    for k in (2, 3, 4, 5, 7, 13, 32):
        for case in range(32):
            C = []
            for l in range(3):
                a = rng.randrange(k)
                u = Q(rng.randint(0, 8), 8)
                C.append([u * (Q(a, k) - (j < a)) for j in range(k)])
            for sstar in [Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1)]:
                for s in [sstar, (Q(999) * sstar + Q(1, 2)) / 1000]:
                    for origin in [Q(-2, 3), Q(-1, 2), Q(-1, 7)]:
                        miss += prices(C, sstar, s, origin)
                        count += 1
    print("Three-row checks", count, "bounds missed without translation", miss)
    require(count == 6720 and miss == 5916)


if __name__ == "__main__":
    check()
