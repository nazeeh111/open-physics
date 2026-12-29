"""Exact checks of the cost at three peaks, including repeated endpoint copies.

Use integer units of 1/(12*k). The switch points of every individual
max of three affine functions lie on the grid. Thus sorting the increments
gives the continuous minimum as well as the discrete one for grid caps.
No formulas for overlap or for the number of marked slots enter the
independent optimizer.
"""

from functools import lru_cache


def branches(k, r, d, unit):
    """Scaled model values with e = 0,...,r shared slots."""
    a = unit * r // k
    b = unit - a
    if unit % (2 * k) or not 0 <= d <= b or not 1 <= r <= k // 2:
        raise ValueError("Bad scale, cap or counts")
    A = min(a, d)
    B = min(b - unit // 2, d)
    return tuple(
        (r - e) * (b - d)
        + (k - r - e) * (a - A)
        + e * (b - B)
        + max(0, (k - r) * A - r * d - e * (A + B))
        for e in range(r + 1)
    )


def allocations(r, t, first=(0, 1)):
    """All sorted lists of nonempty pairs. Append empty pairs afterward."""
    if not r + t:
        yield ()
        return
    for x in range(first[0], r + 1):
        for y in range(first[1] if x == first[0] else 0, t + 1):
            for tail in allocations(r - x, t - y, (x, y)):
                yield ((x, y),) + tail


def checks(stop=11):
    rows = budgets = trials = 0
    for k in range(2, stop + 1):
        for r in range(1, k // 2 + 1):
            unit = k * 12
            a = 12 * r
            b = unit - a
            tables = []
            for pairs in allocations(r, k - r):
                table = pairs + ((0, 0),) * (k - len(pairs))
                if sum(s for s, _ in table) != r or sum(t for _, t in table) != k - r:
                    raise ArithmeticError("Incorrect endpoint totals")
                tables.append(table)
            if len(set(tables)) != len(tables):
                raise ArithmeticError("Repeated table")
            rows += len(tables)

            @lru_cache(None)
            def increments(s, t, d, a=a, b=b, unit=unit):
                costs = [max(0, a - unit * s + x, b - unit * t - x) for x in range(-d, d + 1)]
                changes = [v - u for u, v in zip(costs, costs[1:])]
                if any(x not in (-1, 0, 1) for x in changes) or changes != sorted(changes):
                    raise ArithmeticError("The discrete affine pieces are invalid")
                return costs[0], changes.count(-1), changes.count(1)

            for d in range(b + 1):
                budgets += 1
                best = None
                for table in tables:
                    trials += 1
                    cost = negative = positive = 0
                    for s, t in table:
                        start, neg, pos = increments(s, t, d)
                        cost += start
                        negative += neg
                        positive += pos
                    value = cost - min(negative, k * d) + max(0, positive - k * d)
                    best = value if best is None else min(value, best)
                if best != min(branches(k, r, d, unit)):
                    raise ArithmeticError((k, r, d, unit, best, branches(k, r, d, unit)))
    return rows, budgets, trials


if __name__ == "__main__":
    rows, budgets, trials = checks()
    print(f"{rows} endpoint tables, {budgets} budgets, {trials} table evaluations")
