"""Finite checks for the many-color proof.
Run python3 -BSO budgets.py from the present folder. Uses integer arithmetic.
The checks exercise combinatorial and algebraic consequences, not the
limiting geometry or analytic singular-integral inequalities.
"""

from collections import Counter
from itertools import combinations_with_replacement
from random import Random

checks = Counter()
rng = Random(223193)


def require(ok, tag, *details):
    if not ok:
        raise ArithmeticError(tag, details)
    checks[tag] += 1


def prefix():
    # Every sorted count with cap (N+1)/2 up to common translation.
    for k in range(2, 9):
        for N in range(1, 10):
            for y in combinations_with_replacement(range((N + 1) // 2 + 1), k):
                if min(y) > 0:
                    continue
                nums = list(reversed(y))
                for step in range(2 * k + 1):
                    require(
                        nums == sorted(nums, reverse=True)
                        and 2 * (nums[0] - nums[-1]) <= N + 1,
                        "first-minimum count rule",
                    )
                    q = [sum(nums) - k * i for i in nums]  # actual vector times k
                    require(
                        sum(q) == 0
                        and q == sorted(q)
                        and 2 * (q[-1] - q[0]) <= k * (N + 1),
                        "simplex",
                    )
                    # 2k(q_j − N beta_j) ≤ 2k(v_j − beta_j)
                    # for v=2q/(N+1) and ordinary log-radius parametrization.
                    require(
                        all(
                            (N + 1) * max(2 * u - N * j, 0)
                            <= max(4 * u - (N + 1) * j, 0)
                            for j, u in enumerate(q)
                        ),
                        "ordinary endpoint profile",
                    )
                    nums[nums.index(min(nums))] += 1


def duality():
    # k constrained colors, nonuniform median corrections and ties.
    # Work with unscaled log values, medians arbitrary integers. Start
    # at integral target vector g'/k-s, so row probabilities have an
    # exact integral column target. The common scaling is 4*k*g'.
    for trial in range(180):
        k = rng.randint(2, 15)
        g = k * 32 + 1
        slack = [1] * k
        slack[rng.randrange(k)] -= k  # k times s
        data = []
        for _ in range(g):
            v = [rng.randint(-3, 3) for _ in range(k)]
            w = sum(v)
            data.append([k * x - w for x in v])
        med = []
        signs = [[0] * k for _ in range(g)]
        for j in range(k):
            order = sorted(range(g), key=lambda i: data[i][j])
            med.append(data[order[g // 2]][j])
            for i in range(g // 2):
                signs[order[i]][j] = -1
                signs[order[g - 1 - i]][j] = 1
        S = sum(abs(x - c) for row in data for x, c in zip(row, med))
        # d = s/g + (sign − rowMean)/(4k). Scale by 4 k² g.
        cols = [0] * k
        value = 0
        for vals, row in zip(data, signs):
            s = sum(row)
            d = [4 * k * e + g * (k * h - s) for e, h in zip(slack, row)]
            require(
                sum(d) == 0 and all(0 <= 4 * k * g - z <= 4 * k * k * g for z in d),
                "row simplex with ties",
            )
            for j, x in enumerate(d):
                cols[j] += x
                value += x * vals[j]
        require(
            cols == [4 * k * g * v for v in slack]
            and all((g - y) % k == 0 for y in slack),
            "integral column total",
        )
        require(
            2 * (value - sum(c * x for c, x in zip(cols, med))) >= k * g * S,
            "median gain",
        )
        # Support function pairing at every simulated gap. Test arbitrary
        # off-center medians, negative count sign and nonzero crossings.
        for _ in range(5):
            N = rng.randint(1, 15)
            counts = sorted(
                (rng.randint(0, (N + 1) // 2) for _ in range(k)), reverse=True
            )
            q = [sum(counts) - k * m for m in counts]
            gap = rng.choice(data)
            child = rng.choice(data)

            def psi2k(test, med=med, k=k):
                w = [c - x for c, x in zip(med, test)]
                return max(a * sum(w) - k * sum(w[:a]) for a in range(k))

            lhs = 2 * (N + 1) * sum(u * (v - x) for u, v, x in zip(q, med, child))
            rhs = (N + 1) * (N * psi2k(child) + psi2k(gap)) + 2 * sum(
                u * (y - x) for u, y, x in zip(q, gap, child)
            )
            require(lhs <= rhs, "gap identity and support control")


def envelope():
    # Sums are twice the integer profile (i.e., 2k times the log coefficient).
    # Check all ordered pairs in O(k²) via the baseline and interval gains.
    for k in range(2, 301):
        base = k * (k - 1) // 2

        def gain(c, d):
            end = min(d, 2 * c)
            n = end - c
            return (n * (2 * c - (n - 1))) // 2

        one = max(base + gain(c, k) for c in range(k))
        opt = max(
            base + gain(c, d) + gain(d, k) for d in range(k) for c in range(d + 1)
        )
        c = (2 * (k - 1) + 2) // 3
        require(one == c * (c - 1) // 2 + 2 * c * (k - c), "one profile envelope")
        require(opt == k * (3 * k - 1) // 4, "two profile envelope", k, opt)
        if k <= 10:
            print("width", k, "twice-k-scaled envelopes", base, one, opt)


def paths():
    # Log radii on an integer grid; test every path truncation with active
    # and inactive links, including a child hiding an atom at nonzero depth.
    # A_i log tracks the interior length acquired, b_i is remaining budget.
    for _ in range(15000):
        b = depth = rng.randint(80, 1000)
        A = I = 0
        while b - A >= 1:
            N = rng.randrange(1, 13)
            step = rng.randrange(1, 1 + (b - A) // (N + 1)) if b - A >= N + 1 else 0
            if not step:
                break
            inside = rng.randrange(step + 1) if not A else step
            b -= N * step
            I += inside
            A += inside
            require(I <= b, "annular endpoint ledger")
            # Across a region, interior depth cannot decrease, but growth
            # can fall by any amount compatible with the lower floor.
            A = rng.randint(A, b)
            b = rng.randint(A, b)
            require(I <= A and 0 <= b <= depth, "region ledger")
    for k in range(2, 80):
        for j in range(k - 1):
            for sign in (-1, 1):
                counts = [1] * k
                counts[j] += sign
                counts[-1] -= sign
                delta = [z - 1 for z in counts]
                require(
                    sum(counts) == k
                    and min(counts) >= 0
                    and delta[j] == sign
                    and delta[-1] == -sign,
                    "paired transfer in a k-copy group",
                )


prefix()
duality()
envelope()
paths()
for k in sorted(checks):
    print(checks[k], k)
