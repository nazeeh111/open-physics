"""Independent checks of the first packet. Requires Python 3.9 or newer."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random

runs = Counter()
rng = Random(238)


def require(ok, tag, *detail):
    if not ok:
        raise ValueError(tag, detail)
    runs[tag] += 1


def times(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def coefficients(p, d):
    row, block = [F(1)], [F(1)]
    for t in range(1, d+1):
        block = times(block, p)
        row.extend(block)
        require(len(row) == (t+1)**2, "ordered block lengths")
    return row


def null_vector(columns, m):
    # Incremental elimination by columns. The trace of each pivot expresses
    # the reduced column in the original coordinates.
    n = len(columns)
    pivots = {}
    for j, col in enumerate(columns):
        v = col[:m]
        trace = [F(i == j) for i in range(n)]
        for r in range(m):
            if not v[r]:
                continue
            c = v[r]
            if r in pivots:
                p, h = pivots[r]
                v = [x-c*y for x, y in zip(v, p)]
                trace = [x-c*y for x, y in zip(trace, h)]
            else:
                pivots[r] = [x/c for x in v], [x/c for x in trace]
                break
        else:
            require(any(trace) and all(sum(x*c[r] for x, c in zip(trace, columns)) == 0
                                     for r in range(m)), "null vectors")
            return trace
    raise ArithmeticError("More columns than rows were required")


def select(polys, weights, d):
    cols = [coefficients(p, d) for p in polys]
    w = weights[:]
    snapshots = {}
    for t in reversed(range(d+1)):
        count = (t+1)**2
        while True:
            active = [i for i, x in enumerate(w) if 0 < x < 1]
            if len(active) <= count:
                break
            ids = active[:count+1]
            v = null_vector([cols[i] for i in ids], count)
            move = min((1-w[i])/x if x > 0 else -w[i]/x
                       for i, x in zip(ids, v) if x)
            for i, x in zip(ids, v):
                w[i] += move*x
            require(all(0 <= w[i] <= 1 for i in ids) and
                    any(w[i] in (0, 1) for i in ids), "boundary locks")
        require(all(sum((a-b)*c[r] for a, b, c in zip(w, weights, cols)) == 0
                    for r in range(count)), "preserved coefficient blocks")
        snapshots[t] = w[:]
    require(all(x in (0, 1) for x in w) and sum(w) == sum(weights), "integer selections")
    for t, snap in snapshots.items():
        require(sum(x != y for x, y in zip(snap, w)) <= (t+1)**2, "descending support")
    return w


def order(p):
    d = 1
    while p*3**d > 4**d:
        d += 1
    return d


def round_trials():
    rho = F(3, 4)
    for n in (9, 17, 29):
        for p in (0, 1, 2, 4, n):
            # The three coefficients are ordinary, ascending monomials.
            ps = []
            for j in range(n):
                a, b, c = (F(rng.randrange(0, 9), 16) for _ in range(3))
                ps.append([a, b-a+c, -c])
            if n > 10:
                ps[1:4] = [ps[0]]*3
            initial = [F(p, n)]*n
            d = order(p)
            final = select(ps, initial, d)
            for x in [F(i, 13) for i in range(14)]:
                ys = [a+b*x+c*x*x for a, b, c in ps]
                M = max(ys)
                require(min(ys) >= 0 and M <= rho, "safe real tests")
                for t in range(1, d+1):
                    gap = abs(sum((a-b)*y**t for a, b, y in zip(initial, final, ys)))
                    require(gap <= (t+1)**2*rho**(t-1)*M, "uniform power errors")
                # This logarithm test is numerical. The power tests above are exact.
                loss_gap = sum(float(a-b)*(-log(1-float(y)))/2
                               for a, b, y in zip(initial, final, ys))
                require(loss_gap <= 14*float(M)+1e-12, "numerical log comparisons")


def deficit(z):
    a, b = z
    left, right = a*a+b*b, (1-a)**2+b*b
    high = max(left, right)
    A, B, C = 1-left/high, 1-right/high, 1/high
    return A, B, C


def applications():
    # Work by repeated sites. Every step is weighted by the remaining
    # integer multiplicity, without a degree-size allocation loop.
    for k, q, r in [(2, 400, 1), (3, 300, 0), (5, 420, 2), (8, 312, 7)]:
        n = k*q+r
        sites = [(F(a), F(b)) for a, b in [(0, 0), (1, 0), (2, 0), (3, 0), (6, 1),
                                             (9, 0), (400, 1), (800, 0)]]
        counts = [1, 1, 7, 23, 38, 71, 283]
        counts.append(n-sum(counts))
        coeff = list(map(deficit, sites))
        def y(i, x):
            A, B, C = coeff[i]
            return A*(1-x)+B*x+C*x*(1-x)
        ids = range(len(counts))
        B = 3
        head = [0]*len(counts)
        for j in range(8):
            take = B
            for i in ids:
                near = min(max(sites[i][0], F(j, 8)), F(j+1, 8))
                if y(i, near) > F(3, 4):
                    u = min(counts[i], take)
                    head[i] = max(head[i], u)
                    take -= u
        left = [a-b for a, b in zip(counts, head)]
        top = [0]*len(left)
        for axis in range(3):
            take = 56
            for i in sorted(ids, key=lambda i:-coeff[i][axis]):
                add = min(take, left[i])
                top[i] = max(top[i], add)
                take -= add
        remaining = [a-b for a, b in zip(left, top)]
        a = sum(head)+sum(top)
        require(sum(head) <= 8*B and sum(top) <= 168 and a < q, "reserve sizes")
        alpha = F(q-a, n-a)
        masses = [alpha*x for x in remaining]
        floors = [int(x) for x in masses]
        fractional = [x-f for x, f in zip(masses, floors)]
        polys = [[A, B-A+C, -C] for A, B, C in coeff]
        chosen = select(polys, fractional, order(q))
        packet = [h+t+f+int(v) for h, t, f, v in zip(head, top, floors, chosen)]
        require(all(0 <= x <= z for x, z in zip(packet, counts)) and sum(packet) == q,
                "actual packet quotas")
        # A valid allowance follows from the endpoint sums and concavity of y.
        L = min(sum(c*z[j] for c, z in zip(counts, coeff)) for j in (0, 1))/2
        require(L <= k*B*log(4/3), "promised cell budget")
        for ix in range(101):
            x = F(ix, 100)
            G = sum(c*y(i, x) for i, c in enumerate(top))
            M = max(y(i, x) for i in ids if remaining[i])
            require(G >= 56*M, "overlapping coefficient payments")
            charge = sum(packet[i]*(-log(float(1-y(i, x)))/2 if y(i, x) != 1 else 1+float(L))
                         for i in ids)
            require(charge+1e-10 >= float(alpha*L), "first packet test")


def scalar_checks():
    rho = F(3, 4)
    total = F(0)
    for d in range(1, 401):
        total += F((d+1)**2, 2*d)*rho**(d-1)
        if d >= 3:
            require(total + (2*d+F(25, 2))*rho**d <= F(1663, 128), "telescoping budget")
    for k in range(2, 29):
        for q in range(1, 18):
            for r in range(k):
                n = k*q+r
                for a in range(q):
                    require((n-a) >= k*(q-a) and
                            q*(n-a-k*(q-a)) <= (a+1)*(n-a), "fraction bounds")
                require(F((k-1)*q, k*q-1)-F(k-1, k) == F(k-1, k*(k*q-1)),
                        "equal degree corrections")
    for k, q in product([2, 37, 10**80], [1, 250, 10**100]):
        for a in (0, q-1):
            n = k*q+k-1
            require(q*(n-a-k*(q-a)) <= (a+1)*(n-a), "large-integer bounds")


if __name__ == "__main__":
    scalar_checks()
    round_trials()
    applications()
    for key, value in sorted(runs.items()):
        print(key, value)
    print("First-packet checks passed")
