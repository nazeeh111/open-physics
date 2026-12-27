"""Propose exact covers and portable price certificates for small q.

LP and integer optimization are optional proposal engines. cover_check.py
checks the answer independently without them. Start from any verified
product, including a perturbed one. The guarantee is for the response in
that checkpoint. Exact covers label equal copies and dummy objects.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, exp, log, prod
from pathlib import Path
import check
from check import load, insist
from poly import save
import cover_check
from direct import key, block, compile_factors

GRID = 1 << 54
SCALE = 10**14


def tuples(points, n, q):
    """Locate lower probes on a cosine mesh with local refinement.

    Refine one interior sample, also testing zero and the endpoints.
    The final values themselves are evaluated by integer arithmetic.
    """
    import numpy as np
    data = np.asarray([(float(x), float(y)) for x, y, _ in points]+[(0., 1.)]*(n-len(points)))
    m = max(64, 16*q)
    grid = np.cos(np.arange(m+1)*np.pi/m)
    grid[0], grid[-1] = 1, -1
    v = (grid[None, :]-data[:, 0, None])**2+data[:, 1, None]**2
    v[len(points):] = 1.
    v = np.log(np.maximum(v, 1e-200))
    groups = list(combinations(range(n), q))
    ids = np.asarray(groups)
    probes = []
    for l in range(0, len(ids), 3000):
        rows = ids[l:l+3000]
        logs = v[rows].sum(axis=1)
        # One endpoint is always present in the verifier. Refine the
        # strongest interior sample locally by Newton's method.
        win = np.argmax(logs[:, 1:-1], axis=1)+1
        u = grid[win]
        a, b = grid[win+1], grid[win-1]
        x, y = data[rows, 0], data[rows, 1]
        live = rows < len(points)
        for _ in range(9):
            dx = u[:, None]-x
            r2 = np.maximum(dx*dx+y*y, 1e-100)
            d = (live*dx/r2).sum(axis=1)
            h = (live*(y*y-dx*dx)/(r2*r2)).sum(axis=1)
            u = np.clip(u+d/np.maximum(-h, 1e-60), a, b)
        probes.extend(round(float(t)*GRID) for t in u)
    boxes = [(int((x-r)*GRID//1), ceil((x+r)*GRID), max(0, int((y-r)*GRID//1)))
             for x, y, r in points]+[None]*(n-len(points))

    def floor(i, t):
        box = boxes[i]
        if box is None:
            return GRID**2
        a, b, h = box
        return max(0, a-t, t-b)**2+h*h
    ends = [[floor(i, t) for i in range(n)] for t in (-GRID, 0, GRID)]
    base = [max(prod(f[i] for i in row) for f in ends) for row in groups]
    best = [max(c, prod(floor(i, t) for i in row))
            for c, row, t in zip(base, groups, probes)]
    insist(all(best), "zero lower probe, refine disks or grid")
    return groups, base, best, probes


def optimize(groups, n, q, best, seconds):
    """Float heuristics only. Optimize a fractional cover and an integer one."""
    import numpy as np
    from scipy.optimize import linprog, milp, Bounds, LinearConstraint
    from scipy.sparse import csc_matrix

    m = len(groups)
    mat = csc_matrix((np.ones(q*m), np.asarray(groups).ravel(), np.arange(0, q*(m+1), q)),
                     shape=(n, m))
    cost = np.array([log(x/GRID**(2*q)) for x in best])
    # Solve the price problem with a small active set first. At every
    # pass check separation against ALL tuples. Impose artificial upper
    # caps only while adding columns, then re-solve on the actual rows.
    options = {"dual_feasibility_tolerance": 1e-9,
               "primal_feasibility_tolerance": 1e-9, "time_limit": seconds}
    by_group = {group: i for i, group in enumerate(groups)}
    necessary = [by_group[tuple(range(i, i+q))] for i in range(0, n, q)]
    use = np.ones(m, dtype=bool)
    options_for_prices = []
    if m > 4000:
        use[:] = False
        use[necessary] = True
        use[np.argsort(cost)[:12*n]] = True
        cap = max(1., np.abs(cost).max()+1)
        for _ in range(40):
            dual = linprog(-np.ones(n), A_ub=mat[:, use].T, b_ub=cost[use],
                           bounds=(None, cap), method="highs", options=options)
            if not dual.success:
                break
            gap = mat.T@dual.x-cost
            gap[use] = -np.inf
            needed = np.flatnonzero(gap > 1.e-9)
            if not len(needed):
                options_for_prices.append(dual.x.copy())
                break
            order = needed[np.argsort(-gap[needed])]
            use[order[:max(80, 6*n)]] = True
    lp = linprog(cost[use], A_eq=mat[:, use], b_eq=np.ones(n), method="highs",
                 options=options)
    insist(lp.success, "no LP prices proposed")
    options_for_prices.append(lp.eqlin.marginals)
    # The active LP can have several distinct price vectors, some of
    # which violate omitted rows. Compare them AFTER repairing all rows.
    def feasible(x):
        return x-max(0., float((mat.T@x-cost).max()))/q-2.e-12
    prices = max(map(feasible, options_for_prices), key=np.sum)
    original = [int(GRID**2*exp(float(x))) for x in prices]
    insist(min(original) > 0, "increase price precision")
    candidate = lp.x
    if np.max(np.minimum(abs(candidate), abs(candidate-1))) > 1e-6:
        red = cost-mat.T@prices
        # This short list only supplies a candidate. The universal
        # certificate is checked against every row, including dropped ones.
        use = np.zeros(m, dtype=bool)
        use[necessary] = True
        use[np.argsort(red)[:max(600, 24*n)]] = True
        res = milp(red[use], integrality=1, constraints=LinearConstraint(mat[:, use], 1, 1),
                   bounds=Bounds(0, 1), options={"mip_rel_gap": 1e-11, "time_limit": seconds})
        candidate = res.x
    if candidate is None:
        return original, None
    rows = [groups[int(t)] for t in np.flatnonzero(use)[candidate > .5]]
    if sorted(i for row in rows for i in row) != list(range(n)):
        return original, None
    return original, rows


def compact(inp, old, points, rows, bits):
    """Keep the better certified partition, recompiling at the requested precision."""
    s = check.polynomial(old["polynomial"])
    norms, plans, scores = {}, {}, {}
    d = len(points)

    def register(name, groups):
        plans[name] = sorted([sorted(i for i in row if i < d) for row in groups])
        weight = s[-1]
        for row in plans[name]:
            _, upper, proof = block(points, row, bits)
            norms[key(row)] = proof
            weight *= upper
        scores[name] = weight

    register("start", old["bins"][old["choice"]])
    if rows is not None:
        register("cover", rows)
    choice = min(scores, key=scores.get)
    fresh = {k: old[k] for k in ("kind", "variant", "polynomial", "bias", "roots",
                                 "response_norm", "target_norm")}
    fresh.update(norms=norms, choice=choice, bins=plans, exhaustive=False,
                 compiled=compile_factors(s, points, plans[choice]))
    actual = check.verify(inp, fresh)
    if actual["amplitude"][1] > check.verify(inp, old)["amplitude"][1]:
        return old
    return fresh


def solve(inp, old, bits=40, delta=Q(1, 10**8), budget=200000, seconds=60.,
          max_rows=300000):
    """Always fall back to a verified bound when search runs out of nodes."""
    initial = check.verify(inp, old)
    insist(old["kind"] == "product", "use a product checkpoint")
    k, q, _ = check.target(inp)
    n = k*q
    insist(comb(n, q) <= max_rows, "raise --rows to enumerate this many tuples")
    insist(0 < delta < 1 and 8 <= bits <= 256 and seconds > 0, "parameters")
    s = check.polynomial(old["polynomial"])
    points = check.root_list(s, old["roots"])
    groups, base, low, probes = tuples(points, n, q)
    prices, assignment = optimize(groups, n, q, low, seconds)
    direct = compact(inp, old, points, assignment, bits)
    incumbent = check.verify(inp, direct)["amplitude"][1]
    insist(incumbent <= initial["amplitude"][1], "worsened upper bound")
    den = [prod(prices[i] for i in group) for group in groups]
    insist(all(x >= u for x, u in zip(low, den)), "failed to repair float prices")
    dual = s[-1]*Q(prod(prices), GRID**(2*n))
    full = ceil(SCALE*incumbent/dual)
    target = max(SCALE, ceil(SCALE*incumbent/((1+delta)*dual)))
    selected = cover_check.references(direct, q, points)
    # First try to exclude all competitors, then bound every cover. An
    # exhausted budget leaves the directly checked dual guarantee.
    for cap, exemption in [(full, selected), (target, None), (SCALE, None)]:
        options = [(x*SCALE//u, row) for row, x, u in zip(groups, low, den)
                   if x*SCALE < cap*u]
        try:
            sound, _ = cover_check.covers(options, n, q, cap, SCALE, exemption, budget)
        except cover_check.Limit:
            continue
        if sound:
            break
    else:
        raise ArithmeticError("no certified target")
    sparse = [[i, t] for i, (x, u, t, m) in enumerate(zip(base, den, probes, low))
              if x*SCALE < cap*u and x < m]
    proof = dict(format="cover-1", direct=direct, grid=GRID, scale=SCALE,
                 threshold=cap, exclude_selected=exemption is not None,
                 prices=prices, probes=sparse)
    cover_check.verify(inp, proof, budget)
    return proof


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--resume", type=Path)
    ap.add_argument("--bits", type=int, default=40)
    ap.add_argument("--nodes", type=int, default=200000)
    ap.add_argument("--seconds", type=float, default=60.)
    ap.add_argument("--rows", type=int, default=300000)
    ap.add_argument("--delta", default="1/100000000")
    args = ap.parse_args()
    inp = load(args.input)
    insist(args.input.resolve() != args.output.resolve(), "output would replace input")
    if args.resume:
        insist(args.output.resolve() != args.resume.resolve(), "protect the checkpoint")
        old = load(args.resume)
        if old.get("format") == "cover-1":
            cover_check.verify(inp, old)
            old = old["direct"]
    else:
        from run import generate
        old = generate(inp)
    proof = solve(inp, old, args.bits, Q(args.delta), args.nodes, args.seconds, args.rows)
    save(args.output, proof)
    out = cover_check.verify(inp, load(args.output), args.nodes)
    print(args.output.name, "optimal", out["optimal"], "ratio squared",
          float(out["ratio_squared"]), "all rows", out["tuples"],
          "remaining", out["survivors"], "nodes", out["visits"])


if __name__ == "__main__":
    main()
