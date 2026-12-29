"""Independent integration tests for the triangle solver, standard library.

Run from this directory. No generated input files.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import isqrt, prod
from random import Random

from tri_oracle import log_interval
from triangle import checked, search, solve, target
from triangle_check import Problem, flips, verify


def require(ok, message):
    if not ok:
        raise ValueError(message)


def single_empty():
    """A three-site counterexample when exactly one place is unfilled."""
    q, k, totals = 2, 4, (1, 1, 5)
    rows = [u for u in product(range(3), repeat=3) if sum(u) <= q]

    def norm(u, coords):
        xs = [t for t, m in zip(coords, u, strict=True) for _ in range(m)]
        tests = [Q(-1), Q(1)]
        if len(xs) == 2:
            tests.append(sum(xs) / 2)
        return max(prod(abs(x - y) for x in xs) for y in tests)

    for beta, gamma, ratio in ((Q(-3, 4), Q(1, 4), Q(5, 3)), (Q(-1, 2), Q(1, 2), Q(3))):
        coords = [Q(-1), beta, gamma]
        plans = []
        for table in combinations_with_replacement(rows, k):
            if tuple(map(sum, zip(*table))) != totals:
                continue
            c = prod(norm(t, coords) for t in table)
            plans.append((c, table))
        plans.sort()
        require(
            plans[0][1] == ((0, 0, 1), (0, 0, 2), (0, 1, 1), (1, 0, 1)), "unexpected winner"
        )
        require(plans[0][0] < plans[1][0], "not unique")
        best3 = min(value for value, table in plans if len(set(table)) <= 3)
        require(best3 == ratio * plans[0][0], "penalty")
        print(
            "slack",
            list(map(str, coords)),
            "tables",
            len(plans),
            "winner",
            plans[0],
            "best3",
            best3,
            "factor",
            ratio,
        )
        problem = dict(
            k=k, q=q, sites=[[str(t), m] for t, m in zip(coords, totals, strict=True)]
        )
        try:
            solve(problem)
        except ValueError as exc:
            require("unused capacity" in str(exc), "unexpected refusal")
        else:
            raise ValueError("out-of-scope input accepted")


def endpoints():
    total = Counter()
    for k in (2, 4, 6):
        for q in range(2, 11):
            for twice_radius in sorted({1, 2, 3, 4, 5, q - 1, q, 2 * q}):
                a = Q(1, q)
                ell = max(0, (q - twice_radius + 1) // 2)
                problem = dict(
                    k=k,
                    q=q,
                    sites=[[0, k * q // 2], [str(a), k * (q - 1) // 2], [-1, k // 2]],
                    radius=str(Q(twice_radius, 2)),
                )
                doc = solve(problem, 48)
                report = verify(problem, doc, bits=48)
                cost = report["log_K"]
                L, U = cost["minimum"]
                den = 1 << cost["denominator_power"]
                value = ((1 + a) / (1 - a)) ** (k * ell)
                if value > 1:
                    lo, hi = log_interval((value, value), 120)
                    require(Q(L, den) <= lo <= hi <= Q(U, den), "incorrect forced cost")
                else:
                    require(L == 0, "missed zero")
                require(report["row_norms"] <= 6, "reader overrun")
                total[report["criterion"]] += 1

                # Minimize a rigorous lower bound from ±1 evaluations over
                # *all* rows, including those with more than one copy of −1.
                candidates = []
                inventory = [row[-1] for row in problem["sites"]]
                for x in range(q + 1):
                    for y in range(q + 1 - x):
                        z = q - x - y
                        if any(
                            2 * abs(k * r - m) > k * twice_radius
                            for r, m in zip((x, y, z), inventory, strict=True)
                        ):
                            continue
                        candidates.append((x, y, z, 0 if z else y))
                dp = {(0, 0, 0): 0}
                for _ in range(k):
                    new = {}
                    for (i, j, l), cost0 in dp.items():
                        for x, y, z, cost1 in candidates:
                            key = (i + x, j + y, l + z)
                            if all(t <= m for t, m in zip(key, inventory, strict=True)):
                                new[key] = min(new.get(key, k * q + 1), cost0 + cost1)
                    dp = new
                require(dp[tuple(inventory)] == k * ell // 2, "DP lower bound not tight")
                # On a witness row with a single minus one, all other
                # factors on [−1,0] are bounded by the q−1 power in the text.
                require((1 + a) ** q < 2 * q, "interior comparison")
    print("forced law", dict(total))


def hidden_signs():
    count = 0
    for q in (5, 6, 8, 12, 16, 24, 32, 48, 64):
        den = 1 << (100 * q**3).bit_length()
        for y in range(1, q):
            if 3**y <= 11 * q:
                continue
            n = q - 1 - y

            def bracket(i, a_den=den, q=q, n=n, y=y):
                a = Q(i, a_den)
                b = q - 1 - (n + 1) * a
                disc = b * b + 4 * q * n * a
                digits = 1 << 72
                m = isqrt((disc * digits * digits) // 1)
                tlo, thi = [(b + Q(j, digits)) / (2 * q) for j in (m, m + 1)]
                require(0 < tlo <= thi < 1, "stationary bracket")

                def mono(t):
                    return t**n * ((t + a) / (1 + a)) ** y

                lo, hi = (1 - thi) * mono(tlo), (1 - tlo) * mono(thi)
                endpoint = 2 * ((1 - a) / (1 + a)) ** y
                prior = endpoint * (1 + a) / (1 - a)
                return endpoint, lo, hi, prior

            left, right = 0, den // 2
            while right - left > 1:
                mid = (left + right) // 2
                ey, lo, _, _ = bracket(mid)
                if ey < lo:
                    right = mid
                else:
                    left = mid
            ey, lo, hi, prev = bracket(right)
            require(ey < lo <= hi < prev and right < den // 2, "hidden dyadic separation")
            count += 1
    print("dyadic witnesses", count)


def det(v, w):
    return v[0] * w[1] - v[1] * w[0]


def rel(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def scoring(rows, model, f):
    chosen = sum(f(t) for t in rows)
    eta = max(
        [0] + [f(a) + f(b) - f(c) - f(d) for a, b, c, d in flips(rows) if model.inside(d)]
    )
    return chosen, eta


def exhaustive(q, model, objective):
    vals = {
        (x, y): objective((x, y))
        for x in range(q + 1)
        for y in range(q + 1 - x)
        if model.inside((x, y))
    }
    opt = None
    for a, va in vals.items():
        rest = rel(model.m[:2], a)
        for b, vb in vals.items():
            c = rel(rest, b)
            if c in vals:
                avg = va + vb + vals[c]
                if opt is None or avg < opt:
                    opt = avg
    return opt


def multiplicities(triangle, inv, k):
    v, w = rel(triangle[1], triangle[0]), rel(triangle[2], triangle[0])
    d = det(v, w)
    r = rel(inv[:2], tuple(x * k for x in triangle[0]))
    b, c = det(r, w) * d, det(v, r) * d
    return k - b - c, b, c


def tests_for_triangle(q, tri, stats):
    n = 3
    inventory = (*map(sum, zip(*tri)), n * q - sum(map(sum, tri)))
    m = Problem(dict(k=n, q=q, sites=[[i - 1, t] for i, t in enumerate(inventory)]), 48)
    checked(tri, m, *target(m))
    if any(sum(i * j for i, j in zip(rel(x, z), rel(y, z))) < 0 for x, y, z, _ in flips(tri)):
        stats["obtuse_seeds"] += 1
    for c, s in ((-4, 1), (5, 2), (-2, 0)):

        def f(t, c=c, s=s):
            x, y = t
            return (x + c * y) ** 2 + s * (x * x + y * y) + abs(2 * x - 3 * y - 2)

        opt = exhaustive(q, m, f)
        for uncertainty in (0, 4):

            def radius(t, uncertainty=uncertainty):
                return uncertainty * ((t[0] + 3 * t[1]) % 4)

            def descend(a, b, c, d, f=f, radius=radius):
                return f(a) + f(b) - f(c) - f(d) > sum(radius(t) for t in (a, b, c, d))

            history = []
            solved = search(m, descend, seed=tri, save=history.append)
            require(len(history) <= 3 * q.bit_length() + 7, "phase count")
            stats["searches"] += 1
            stats["phases"] += len(history) - 1
            for trial in history:
                mult = multiplicities(trial, inventory, n)
                require(min(mult) >= 0, "invalid weights")
                cost = sum(t * f(v) for t, v in zip(mult, trial, strict=True))
                _, error = scoring(trial, m, f)
                require(0 <= cost - opt <= n * (1 + 2 * q) * error, "linear support error")
                stats["triangles"] += 1
            require(history[-1] == solved, "save order")
            if uncertainty:
                require(error <= 48, "final local uncertainty")
                stats["suboptimal_returns"] += int(cost > opt)
            else:
                require(error == 0 and cost == opt, "exact search defect")


def searches():
    stats = Counter()
    rng = Random(5312)
    for q in (3, 5, 7, 9):
        rows = [(x, y) for x in range(q + 1) for y in range(q - x + 1)]
        tri = [
            (a, b, c)
            for a, b, c in combinations(rows, 3)
            if abs(det(rel(b, a), rel(c, a))) == 1
        ]
        for t in rng.sample(tri, min(len(tri), 96)):
            tests_for_triangle(q, t, stats)
    print("initial and final signs", dict(stats))


def linear_gap():
    for M in [2, 3, 5, 8, 13, 100, 10**20]:
        q = 3 * M - 1
        tri = [(M - 1, M), (M, M - 1), (M, M)]
        m = Problem(dict(k=2, q=q, sites=[[-1, 2 * M - 1], [0, 2 * M - 1], [1, 2 * M]]), 48)

        def f(t, M=M):
            a, b = M - t[0], M - t[1]
            return max(-M * a, -b + M * (a - 1))

        def add(x, y):
            return tuple(t + r for t, r in zip(x, y))

        short = [(M - 1, 0), (M, 2 * M - 1)]
        require(sum(map(f, short)) == -M, "witness gain")
        require(add(*short) == add(*tri[:2]), "wrong witness")
        require(all(m.inside(u) for u in tri + short), "domain")
        require(scoring(tri, m, f) == (0, 1), "defect")
    print("linear gap seven widths through M=10^20")


if __name__ == "__main__":
    single_empty()
    endpoints()
    hidden_signs()
    linear_gap()
    searches()
