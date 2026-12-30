"""Generate a cyclic allocation or a small linear program on row types.

The independent checker in row_model.py does not need the simplex solver.
"""

from collections import Counter
from math import lcm

from check import insist
from row_model import Model, cyclic, initial, pack, parity, valid_cut


def tightest(m, x, seen):
    """Try violated odd-set inequalities only in low dimension."""
    if m.s > 12:
        return None
    used = [(u, t) for u, t in zip(m.rows, x, strict=True) if t]
    best = None
    smallest = 1
    for a in range(1, 1 << (m.s + 1)):
        if a in seen or not valid_cut(a, m.k, m.m):
            continue
        score = sum(t for u, t in used if parity(a, u))
        if score < smallest:
            smallest, best = score, a
            if not score:
                break
    return best


def optimize(m, system, masks, penalty=None):
    from small_lp import maximize

    rhs = (m.k, *m.m)
    n = len(rhs)
    scale = 2 * m.k if penalty else 0
    objective = [scale * (penalty[u] if penalty else 0) - m.norm(u)[1] for u in m.rows]
    x, y = maximize(system, objective)
    insist(x is not None, "legal rows unexpectedly infeasible")
    den = lcm(*(v.denominator for v in y))
    weights = [int(v * den) for v in y]
    p = [weights[2 * i + 1] - weights[2 * i] for i in range(n)]
    cuts = [[a, v] for a, v in zip(masks, weights[2 * n :], strict=True)]
    return x, dict(prices=p, cuts=cuts, isolate=bool(penalty), denominator=den)


def rounded(m, x):
    """Floor LP multiplicities and cyclically round the residual inventory."""
    plan = Counter({u: int(t) for u, t in zip(m.rows, x, strict=True) if t >= 1})
    k = m.k - sum(plan.values())
    if k:
        rem = tuple(z - sum(u[i] * t for u, t in plan.items()) for i, z in enumerate(m.m))
        plan.update(cyclic(rem, k, sorted(range(m.s), key=m.z.__getitem__)))
    return plan


def solve(data, pool, bits, limit=None):
    m = Model(data, pool, bits, limit)
    plan = initial(m)

    def result(dual=None):
        return dict(slots=pack(plan), dual=dual, bits=bits, format="row-prices-1")

    if limit is None or m.unit(plan) or m.forced(plan):
        return result()
    constraints = []
    for a, b in zip(zip(*((1, *u) for u in m.rows), strict=True), (m.k, *m.m), strict=True):
        constraints.extend([(a, b), (tuple(-v for v in a), -b)])
    masks = []

    def upper(plan):
        return sum(t * m.norm(u)[1] for u, t in plan.items())

    while True:
        x, proof = optimize(m, constraints, masks)
        candidate = rounded(m, x)
        if upper(candidate) <= upper(plan):
            plan = candidate
        if m.unit(plan):
            return result()
        if all(t.denominator == 1 for t in x) or len(masks) >= 24:
            break
        a = tightest(m, x, masks)
        if a is None:
            break
        masks.append(a)
        constraints.append((tuple(-parity(a, u) for u in m.rows), -1))

    penalty, _ = m.exposure(plan, masks)
    if penalty:
        _, strong = optimize(m, constraints, masks, penalty)
        if m.bound(plan, strong) > m.bound(plan, proof):
            proof = strong
    return result(proof)
