"""Direct tests of the public sign interface and the three inventory-only rules.

Run python3 -BSO software/tests.py. All decisions use integer or rational
arithmetic. A test fails by raising an exception, also with assertions off.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import prod
from random import Random

from hidden import THRESHOLD, allocate, blind


def need(test, label):
    if not test:
        raise ArithmeticError(label)


def feasible(t, k, q, m, bounds):
    need(sum(n for _, n in t) == k, "number of rows")
    need(all(type(n) is int and n > 0 for _, n in t), "integer weights")
    need(tuple(sum(n * u[j] for u, n in t) for j in range(3)) == m, "inventory")
    for u, _ in t:
        need(len(u) == 3 and sum(u) == q, "row size")
        for v, (a, b) in zip(u, bounds, strict=True):
            need(type(v) is int and a <= v <= b, "count bounds")


def initial():
    # Rationally isolate the switch exp(64) used by allocate.
    total = term = F(1)
    for i in range(1, 301):
        term *= F(64, i)
        total += term
    need(
        THRESHOLD - 1 < total < total + term * F(64, 301 - 64) < THRESHOLD, "exponential cutoff"
    )

    # Figure 1. The real sites are all in [-1/2,1/2].
    for roots, costs in [
        ((0, F(-1, 2), F(1, 2)), (1, 3)),
        ((F(1, 11), F(-1, 2), F(-1, 3)), (F(625, 216), F(3125, 2592))),
    ]:

        def norm(u, z=roots):
            return max(
                prod(abs(x - r) ** a for a, r in zip(u, z, strict=True)) for x in (-1, 1)
            )

        m = (10, 1, 1)
        together = norm((6, 0, 0)) * norm((4, 1, 1)) / norm(m)
        separate = norm((5, 1, 0)) * norm((5, 0, 1)) / norm(m)
        need((together, separate) == costs, "opening example")

    for k, q, m, test, beta, bounds in [
        (1, 2, (1, 1, 0), 0, 0, None),
        (2, 3, (4, 0, 1), 0, 0, None),
        (2, 3, (4, -1, 3), 0, 0, None),
        (2, 3, (4, 1, 1), 0, F(-1, 3), None),
        (2, 3, (4, 1, 1), 0, 0.5, None),
        (2, 3, (4, 1, 1), 0, 0, ((1, 2), (1, 2), (0, 3))),
        (2, 3, (4, 1, 1), True, 0, None),
        (2, 3, (4, 1, 1), -2, 0, None),
    ]:
        try:
            allocate(k, q, m, lambda *args, out=test: out, beta, bounds)
        except ValueError:
            continue
        raise ArithmeticError("bad input or invalid sign accepted")


def direct():
    """Dynamic programming with exact squared endpoint norms, no triangle routines."""
    rng = Random(138121)
    claims = Counter()
    for case in range(640):
        q = rng.randrange(1, 7)
        k = rng.randrange(2, 6)
        cuts = (0, *sorted(rng.choices(range(k * q + 1), k=2)), k * q)
        m = tuple(b - a for a, b in zip(cuts, cuts[1:]))
        box = tuple(
            (rng.randrange(n // k + 1), rng.randrange((n + k - 1) // k, q + 1))
            if case % 2
            else (0, q)
            for n in m
        )
        # The ordinary complex coordinates are (a+bi)/8 with |a|<=4.
        # For the unused-degree label both endpoint squared scores are 64.
        sites = tuple((rng.randrange(-4, 5), rng.randrange(-12, 13)) for _ in range(3))
        empty = case % 5 == 0
        endpoint = tuple(
            tuple(
                64 if empty and i == 2 else (x - a) ** 2 + b * b
                for i, (a, b) in enumerate(sites)
            )
            for x in (-8, 8)
        )
        rows = [(a, b, q - a - b) for a in range(q + 1) for b in range(q + 1 - a)]
        value = {
            u: max(prod(r**n for r, n in zip(e, u, strict=True)) for e in endpoint)
            for u in rows
            if all(a <= v <= b for v, (a, b) in zip(u, box, strict=True))
        }

        @lru_cache(maxsize=None)
        def best(t, total, cost=value):
            if t == 1:
                return cost.get(total)
            result = None
            for row, v in cost.items():
                if any(r > n for r, n in zip(row, total, strict=True)):
                    continue
                rest = best(t - 1, tuple(n - r for r, n in zip(row, total, strict=True)))
                if rest is not None and (result is None or result > v * rest):
                    result = v * rest
            return result

        queries = []

        def oracle(u, v, w, t, cost=value, record=queries):
            need(
                tuple(x + y for x, y in zip(u, v, strict=True))
                == tuple(x + y for x, y in zip(w, t, strict=True)),
                "pair sum",
            )
            det = (u[0] - w[0]) * (u[1] - t[1]) - (u[0] - t[0]) * (u[1] - w[1])
            need(abs(det) == 1, "area")
            d = cost[u] * cost[v] - cost[w] * cost[t]
            record.append(d)
            return (d > 0) - (d < 0)

        run = allocate(k, q, m, oracle, bounds=box)
        feasible(run.table, k, q, m, box)
        need(len(run.table) <= 3 and run.calls == len(queries), "support and calls")
        need(prod(value[row] ** n for row, n in run.table) == best(k, m), "global minimum")
        claims[run.stop] += 1
        claims["queries"] += len(queries)
        claims["ties"] += queries.count(0)
        best.cache_clear()
    need(all(claims[key] for key in ("support", "face", "equal rows", "ties")), "coverage")
    print("640 exact dynamic-programming comparisons", dict(claims))


def huge():
    # Use the equal-width two-endpoint construction of example.py in
    # all six column orders. At the unique optimum both rows balance.
    checks = 0
    classes = Counter()
    for degree in (THRESHOLD - 1, THRESHOLD, 2**129):
        q = degree
        j = q // 7
        a = (q - 1 - j, -j - 1, j * (j + 1) - (q - 1 - j) ** 2)
        m = (q, q - 1, 1)
        b = ((0, q), (0, q - 1), (0, 1))
        for indices in permutations(range(3)):
            box = tuple(b[i] for i in indices)
            counts = tuple(m[i] for i in indices)

            def score(u, order=indices, weights=a):
                return max(0, sum(weights[i] * v for i, v in zip(order, u, strict=True)))

            def compare(u, v, w, t, f=score):
                d = f(u) + f(v) - f(w) - f(t)
                return (d > 0) - (d < 0)

            for beta in (F(0), F(1, 8), F(15, 16), F(1) - F(1, q * q), F(1)):
                run = allocate(2, q, counts, compare, beta, box)
                feasible(run.table, 2, q, counts, box)
                regret = sum(n * score(row) for row, n in run.table)
                need(F(2 * regret, abs(a[2])) <= beta, "normalized regret")
                if beta == 1 and q >= THRESHOLD:
                    need(run.calls <= 5, "five-comparison budget")
                classes[run.stop] += 1
                checks += 1
    rng = Random(682)
    sign_hist = Counter()
    for trial in range(1000):
        k = rng.choice([3, 6, 17, 10**17 + 1, 10**88 + 7])
        q = THRESHOLD + rng.randrange(10**32)
        i, j = sorted(rng.sample(range(1, 10**12), 2))
        x, y = k * q * i // 10**12, k * q * j // 10**12
        m = (x, y - x, k * q - y)
        # Signed log distances in units log(2)/M. This corresponds
        # to three central real points z=(1-2^(a/M))/(1+2^(a/M)).
        u, v = rng.randrange(-127, 128), rng.randrange(-127, 128)
        a = (u * m[2], v * m[2], -u * m[0] - v * m[1])
        M = max(1, *map(abs, a))

        def height(row, weights=a):
            return max(0, sum(c * r for c, r in zip(weights, row, strict=True)))

        def sign(r, s, t, w, f=height):
            val = f(r) + f(s) - f(t) - f(w)
            return (val > 0) - (val < 0)

        run = allocate(k, q, m, sign, F(1))
        feasible(run.table, k, q, m, ((0, q),) * 3)
        need(run.calls <= 5, "prefix budget")
        # Jensen lower bound is zero. D/log(2) > bit_length(q).
        regret = sum(n * height(row) for row, n in run.table)
        need(k * regret <= (k * k // 4) * M * q.bit_length(), "large-degree bound")
        classes[run.stop] += 1
        sign_hist[run.calls] += 1
        checks += 1
    need(classes["short strips"] and classes["three flips"] and sign_hist[5], "coverage")
    print("large-degree cases", checks, dict(classes), "prefix counts", dict(sign_hist))


def narrow():
    # Two consecutive Fibonacci numbers force short runs in alternating strips.
    # The three signed distances are c_i*log(2)/M with
    # c_i=k*q*t_i - <t,m>, t=(a,b,0). Their sites are central
    # for M=max |c_i|. Since <c,m>=0, K equals the product of
    # endpoint gains. Convexity supplies the baseline K>=1.
    a, b = 1, 1
    for _ in range(42):
        a, b = b, a + b
    counts = []
    for q in (2**20, 2**96):
        for k in (2, 3, 4, 5, 9):
            x = k * q // 3
            y = x + 1
            m = (x, y, k * q - x - y)
            c = tuple(k * q * t - a * x - b * y for t in (a, b, 0))
            M = max(map(abs, c))

            def value(u, weights=c):
                return max(0, sum(t * w for t, w in zip(u, weights, strict=True)))

            def sign(u, v, r, s, f=value):
                d = f(u) + f(v) - f(r) - f(s)
                return (d > 0) - (d < 0)

            exact = allocate(k, q, m, sign)
            run = allocate(k, q, m, sign, F(9, 10))
            feasible(run.table, k, q, m, ((0, q),) * 3)
            need(run.stop == "width" and run.calls < exact.calls, "width cutoff")
            gap = sum(n * value(u) for u, n in run.table) - sum(
                n * value(u) for u, n in exact.table
            )
            need(0 <= 10 * k * gap <= 9 * M * (k * k // 4) * q.bit_length(), "width tolerance")
            counts.append(run.calls)
    print("width stops", len(counts), "minimum and maximum signs", min(counts), max(counts))


def zero():
    rng = Random(922)
    checks = 0
    for trial in range(1250):
        k = rng.choice([2, 3, 4, 5, 6, 7, 16, 99, 1000, 10**106 + 9])
        q = rng.choice([1, 5, 11, 12, 13, 2**31, 2**129])
        x, y = sorted((rng.randrange(k * q + 1), rng.randrange(k * q + 1)))
        m = (x, y - x, k * q - y)
        fill, i, j = sorted(range(3), key=lambda r, c=m: -c[r])
        for criterion in ("worst", "half", "expected"):
            law = blind(k, q, m, criterion)
            need(1 <= len(law) <= 2 and sum(w for w, t in law) == 1, "law")
            avg_plus = avg_minus = F(0)
            for w, table in law:
                need(type(w) is F and 0 < w <= 1, "weights")
                feasible(table, k, q, m, ((0, q),) * 3)
                need(len(table) <= 4, "compressed support")
                p = n = 0
                for u, c in table:
                    r, s = k * u[i] - m[i], k * u[j] - m[j]
                    need(
                        max(abs(r), abs(s)) < k and abs(k * u[fill] - m[fill]) < 2 * k,
                        "rounding",
                    )
                    p += c * max(0, r + s)
                    n += c * max(0, r - s)
                avg_plus += w * p
                avg_minus += w * n
            if q >= 12:
                if criterion == "worst":
                    need(
                        len(law) == 1
                        and max(avg_plus, avg_minus) <= (3 * k // 2 + 1) ** 2 // 8,
                        "worst price",
                    )
                elif criterion == "expected" and k != 3:
                    b = (k + 1) // 4
                    g = F((k - b) * ((k + 2 * b) ** 2 - k % 2), 4 * (k + 2 * b))
                    need(max(avg_plus, avg_minus) <= g, "expected price")
                elif criterion == "half":
                    for sign in (-1, 1):
                        good = F(0)
                        for w, table in law:
                            price = sum(
                                c * max(0, k * u[i] - m[i] + sign * (k * u[j] - m[j]))
                                for u, c in table
                            )
                            good += w * (price <= k * k // 4)
                        need(good >= F(1, 2), "half-price law")
            checks += 1
    for d in (20, 100, 1000, 10000):
        q = 1 << d
        m = (3 * q - 3, 2, 1)
        law = blind(3, q, m, "expected")
        e = sum(w * c for w, t in law for row, c in t if row[1:] == (1, 1))
        need(F(2, 3) <= e < F(4, 5), "three-row correction")
    print("inventory-only laws", checks, "plus four three-row corrections")


if __name__ == "__main__":
    initial()
    direct()
    huge()
    narrow()
    zero()
