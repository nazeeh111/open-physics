"""Exact checks of the short-pair proof in Section 7.

Python 3.12, standard library. No floating point evaluations of logarithms.
The last test enumerates all balanced splits, including those that break pairs.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, isqrt, prod
from random import Random


def need(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def disk_constraints():
    # A diagonal quadratic centered in a disk of unit radius.
    # Its value minus its averaged first-order Taylor polynomial is
    # 1/2 (a*x^2 + b*y^2) + (a+b)/8 for Hessian diag(a,b).
    checks = 0
    for a, b in product(range(-7, 8), repeat=2):
        for x, y in product(range(-4, 5), repeat=2):
            if x * x + y * y <= 16:
                need(
                    abs(a * x * x + b * y * y + 4 * (a + b)) <= 64 * max(abs(a), abs(b)),
                    "affine projection",
                )
                checks += 1
    print("disk Taylor remainder tests", checks)

    # Check the greedy finite-disk argument separately on atomic data. The
    # measure for the proof is continuous, while here disk boundaries can tie.
    rng = Random(70120)
    total = 0
    for m in (101, 173, 257, 769):
        sources = [(rng.randrange(-500, 501), rng.randrange(-500, 501)) for _ in range(m)]
        targets = [(rng.randrange(-550, 551), rng.randrange(-550, 551)) for _ in range(100)]

        def dist(p, q):
            return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

        proposed = [(sorted(dist(p, q) for q in sources)[99], p) for p in targets]
        disks = []
        for r2, p in sorted(proposed, reverse=True):
            if all(dist(p, x) > a for a, x in disks):
                disks.append((r2, p))
        need(all(any(dist(p, x) <= a for a, x in disks) for p in targets), "coverage")
        need(all(sum(dist(p, x) <= a for a, x in disks) <= 6 for p in sources), "overlap")
        need(100 * len(disks) <= 6 * m, "count")
        total += len(targets)
    print("covering tests on finite proxy measures", total)


def halving():
    # Three affine coefficients on each disk, plus the real monomials of
    # positive degrees at most floor(sqrt(m)/4).
    tried = 0
    for m in [*range(100, 5001), *[2**j + 13 for j in range(7, 250)]]:
        d = isqrt(m) // 4
        need(2 * (3 * max(1, 6 * m // 100) + d * (d + 3) // 2) < m, "too many constraints")
        tried += 1
    print("constraint counts", tried)
    for degree in range(2, 302):
        # After this many free variables there are no more contributions
        # to the degree-j term until the last stage, by the moment constraints.
        m = max(100, 16 * degree**2)
        seen = 0
        while m:
            if m < 100 or isqrt(m) // 4 < degree:
                seen += m
            m //= 2
        need(seen < 2 * (101 + 16 * degree**2), "tail budget")
    print("per-degree tail budgets", 300)


K = 2**16


def local_tree():
    # Bounds for log 2 from 2*sum(3^(-2j-1)/(2j+1)), j>=0.
    eta = F(1, 10**6)
    lower = 2 * (F(1, 3) + F(1, 81))
    upper = F(2, 3) + F(2, 81) / (1 - F(1, 9))
    need(F(69, 100) < lower and 16 * lower > 11 and 16 * upper < F(56, 5), "log bounds")
    shift = F(1, K - 1)
    need(2 - 2 * shift - eta / K > F(3, 2), "other subtree")
    need(F(2, 3) * (shift + F(1, K)) <= F(2, K), "first term")
    need(F(2, 3) / (1 - F(2, K)) < 1, "moving second roots")
    need(F(2, K) + F(128, K - 128) < F(132, K), "edge error")
    need(lower - shift - eta > F(68, 100), "both signs negative")
    need(shift + eta <= F(2, 100), "ancestor displacement")
    need(F(98, 100) / (1 + F(102, 100) ** 2) > F(9, 20), "pair contribution")

    # Extreme values suffice for the affine inequalities in D or B0.
    def error(d):
        return 132 * (d + eta) / K

    need(F(1, 5) - F(56, 5 * 64) >= F(1, 40) > 0, "admissible large child")
    need(F(11, 128) > F(1, 40), "other large child")
    need(F(1, 40) - F(132, K) - F(1, 320) > 0, "large slope")
    need(F(128, 40) - 2 - error(128) > F(128, 320) + F(81, 200) * eta, "large threshold")
    need(error(128) < F(26, 100), "small error")
    need(2 * (F(11, 4) - F(13, 100) - F(1, 5)) > 2 + F(81, 200) * eta, "negative child")
    need(F(68 - 26, 100) > F(2, 5) + F(81, 200) * eta, "negative pair")
    need(F(8, 5) - 1 - error(8 * eta) / eta > F(8, 320) + F(81, 200), "split with imbalance")
    need(F(45, 100) - error(8 * eta) / eta > F(8, 320) + F(81, 200), "split without imbalance")
    print("tree induction constants checked at K", K)


def kernel(d, t):
    # The squared normalized finite sum equals
    # (1 - T_d(c))/(d^2 * (1 - c)), c = cos(theta) = 1 - t^2/8.
    if t == 0:
        return F(1)
    c = 1 - t * t / 8
    p, q = F(1), c
    for _ in range(1, d):
        p, q = q, 2 * c * q - p
    return (1 - q) / (d * d * (1 - c))


def contact():
    count = 0
    for delta in (F(1, 2), F(1, 3), F(1, 5), F(3, 13)):
        ell = ceil(F(11, 2) / delta)
        grid = {F(j, 16) for j in range(-32, 33)}
        grid.update(delta * j / 16 for j in range(-16, 17))
        for t in grid:
            p = (kernel(ell, t) + kernel(ell + 1, t)) / 2
            u = abs(t) / delta
            cap = 1 - u**2 / 4 if u <= 1 else F(64, 121) / u**2
            need(0 < p <= cap and (t != 0 or p == 1), "kernel")
            if u == 1:
                need(p <= F(64, 121), "kernel at junction")
            count += 1
    print("rational kernel values", count)

    need(F(1, 2) + F(5, 4) + F(2, 9) < 2, "near coefficient")
    need(32 * F(64, 121) ** 10 < F(1, 8), "far coefficient")
    need(F(51, 100) * 6 < F(31, 10), "angle range")

    # n is the prescribed degree bound. h is computed using only integers.
    count = 0
    for M in (*range(1, 33), *((1 << k) - 1 for k in range(6, 61))):
        L = (M + 1).bit_length() - 1
        for k in range(203):
            for n in sorted({1 << k, (1 << (k + 1)) - 1}):
                h = min(L, max(1, (n.bit_length() - 1 - 5) // 17))
                if h == 1:
                    need(n >= 1, "linear block")
                else:
                    m = 2**h - 1
                    inv = K**h // 8
                    ell = ceil(F(11 * inv, 2))
                    degree = 2 * m + 2 * (m + 1) + 20 * m * ell
                    need(m <= M and 2 * degree <= 2**8 * m * inv <= n, "degree bound")
                count += 1
    print("degree budgets", count)
    s = F(1, 2**12)
    need(2 + 512 / (1 - F(128, K)) <= 520 and 520 * s < F(1, 5), "endpoint edges")
    need((F(81, 200) - 3 * s) / 2 > F(1, 5), "endpoint loss")
    need(F(81, 200) - F(4, 999) >= F(2, 5), "full rounding")
    need(F(1, 5) - F(4, 999) >= F(1, 8), "budget rounding")


def heights(M, E, L, unit, points, tests, remote):
    # Evaluate the polynomial construction at the tests without expanding
    # its enormous powers. Off-diagonal Lagrange squares vanish exactly.
    # Make the first test the common maximizing point of both half lists.
    m = 2**L - 1 if remote else M
    delta = F(8 if remote else 1, (1 if remote else 2) * K**L)
    eps = F(1, 1000 * E)
    need(
        len(tests) <= m + 2
        and all(b - a >= 3 * delta * unit for a, b in zip(tests, tests[1:])),
        "spacing",
    )
    ell = ceil(F(11, 2) / delta)
    degree = 2 * m + 2 * (len(tests) - 1) + 20 * m * ell
    need(degree <= 2**7 * m / delta, "contact degree")
    for half in (points[::2], points[1::2]):
        need(len(half) == M and all(y >= delta * unit for _, y in half[:m]), "root clearance")
        attained = []
        for j, x in enumerate(tests):
            denoms = [(x - u) ** 2 + r * r for u, r in half]
            q = F(prod(denoms), unit ** (2 * M))
            # Choose the rational test height c by rounding down
            # (1 - offset)*q^(-1/4), where q = |Q_i(x)|^2.
            offset = eps / 4 if j == 0 else 3 * eps / 4
            goal = (1 - offset) ** 4 / q
            scale = 1 << (64 + max(0, q.numerator.bit_length() - q.denominator.bit_length()))
            c = F(isqrt(isqrt((scale**4 * goal.numerator) // goal.denominator)), scale)
            attained.append(c**4 * q)
            slope = -sum(F(unit * (x - u), 2 * d) for (u, _), d in zip(half, denoms))
            lag = 2 * sum(F(unit, x - y) for y in tests if y != x)
            a = (slope - lag) / (2 * m)
            need(abs(a) * delta <= 1 and 2 * m * a + lag == slope, "matching derivative")
        need((1 - eps) ** 4 <= min(attained) and max(attained) == attained[0] < 1, "same peak")


def tree(M, E, depth=None):
    # Unit integer coordinates, with eta=1/E. The default case pads one
    # leaf. With an explicit depth all spare roots coincide at a real R.
    L = (M + 1).bit_length() - 1 if depth is None else depth
    sites = [(0, E * K**L)]
    points = []
    tests = set()
    unit = (2 if depth is None else 2**12) * E * K**L
    for _ in range(L):
        new = []
        for c, r in sites:
            need(r % E == 0 and r % K == 0, "source grid")
            points.extend(((c, r), (c + r // E, r)))
            new.extend(((c - r, r // K), (c + r, r // K)))
        sites = new
    tests.update(x for x, _ in sites)
    padding = sites[0]
    if depth is not None:
        padding = ((3 * M + 1) * unit, 0)
        tests.add(unit)
    points.extend([padding] * (2 * M - len(points)))
    need(len(points) == 2 * M and all(abs(x) <= unit for x in tests), "test scale")
    for i in range(0, 2 * M, 2):
        a, r = points[i]
        b, t = points[i + 1]
        if depth is not None and r == 0:
            need(a == b > unit and t == 0, "far pair")
        else:
            need(
                r == t and r > 0 and abs(a) <= unit and 0 <= E * (b - a) <= r, "pair condition"
            )
    heights(M, E, L, unit, points, sorted(tests), depth is not None)
    table = [[(u - x) ** 2 + r * r for u, r in points] for x in sorted(tests)]
    return L, table


def assignments(M, table):
    # Force the first label into F to quotient by exchanging the bins.
    for ids in combinations(range(1, 2 * M), M - 1):
        first = (0, *ids)
        second = tuple(j for j in range(1, 2 * M) if j not in ids)
        low, high = None, None
        for row in table:
            x = prod(row[i] for i in first)
            y = prod(row[i] for i in second)
            if low is None or x * low[1] < y * low[0]:
                low = x, y
            if high is None or x * high[1] > y * high[0]:
                high = x, y
        yield first, low, high, (x, y)


def exhaustive():
    E = 10**6
    checks = 0
    remote = 0
    for M in range(1, 9):
        L, table = tree(M, E)
        num = 0
        for _, low, high, _ in assignments(M, table):
            # exp(2 osc S) >= high/low. With z=8*L/(5*E)<1, proving
            # high/low > 1/(1-z) implies osc S > 4*L/(5*E).
            need((5 * E - 8 * L) * high[0] * low[1] > 5 * E * high[1] * low[0], "oscillation")
            need((100 * E - 81 * L) * high[0] > 100 * E * high[1], "positive orientation")
            need((100 * E - 81 * L) * low[1] > 100 * E * low[0], "negative orientation")
            num += 1
        print("pairs", M, "leaves", len(table), "balanced splits", num, flush=True)
        checks += num
        for h in range(2, L + 1):
            _, table = tree(M, E, h)
            m = 2**h - 1
            for first, low, high, end in assignments(M, table):
                # The endpoint test is last. Orient the tree total to be
                # nonpositive, and check the corresponding leaf inequality
                # exp(2*sign*(S(x)-S(1))) > 1 / (1 - 0.80*h/E).
                if sum(i < 2 * m for i in first) <= m:
                    x, y = high[0] * end[1], high[1] * end[0]
                else:
                    x, y = end[0] * low[1], end[1] * low[0]
                need((5 * E - 4 * h) * x > 5 * E * y, "endpoint and leaf")
                remote += 1
    need(checks == 8788 and remote == 16935, "number of cases")
    print("all balanced splits checked", checks)
    print("tree and endpoint comparisons", remote)


if __name__ == "__main__":
    disk_constraints()
    halving()
    local_tree()
    contact()
    exhaustive()
