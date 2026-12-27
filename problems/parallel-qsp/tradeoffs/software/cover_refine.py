"""Refine a cover proof with pair branching and subset-row inequalities.

SciPy supplies proposals. The portable certificate contains only integers,
a binary tree and the existing direct proof. A previous tree can guide a
regeneration without relying on the correctness of its cuts or prices.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, exp, log, prod
from pathlib import Path
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix, csc_matrix, eye, hstack, vstack
import check
import cover
import cover_check
from check import load, insist
from poly import save

DEN = 1 << 50
LP = {"primal_feasibility_tolerance": 1.e-9, "dual_feasibility_tolerance": 1.e-9}


def odd_subsets(mat, costs, ids, n, q, rounds=8):
    """Look for violated rank-one cuts. Incomplete separation is safe."""
    rows, rhs, answer = [], [], []
    by_object = mat.tocsr()
    tri = np.asarray(list(combinations(range(n), 3)), dtype=int)
    for _ in range(rounds):
        result = linprog(costs, A_eq=mat, b_eq=np.ones(n),
                         A_ub=np.asarray(rows) if rows else None,
                         b_ub=rhs or None, method="highs", options=LP)
        insist(result.success, "restricted master infeasible")
        use = np.flatnonzero(result.x > 1.e-7)
        if not np.any(result.x[use] < 1-1.e-7):
            break
        # Find all violated triples for cubics. A column containing
        # all three vertices counts once, instead of three times.
        found = []
        if q == 3 and n >= 3:
            pairs = np.zeros((n, n))
            for i, j in combinations(range(3), 2):
                np.add.at(pairs, (ids[use, i], ids[use, j]), result.x[use])
            hit = sum(pairs[tri[:, i], tri[:, j]] for i, j in combinations(range(3), 2))
            index = {tuple(t): j for j, t in enumerate(tri)}
            hit[[index[tuple(ids[j])] for j in use]] -= 2*result.x[use]
            found = tri[hit > 1+1.e-7].tolist()
        if not found:
            # For odd S the total weight on columns of odd intersection
            # must be at least one. A parity MILP looks for a violation.
            m = len(use)
            w = np.r_[np.zeros(n), result.x[use], np.zeros(m+1)]
            rows1 = hstack([mat[:, use].T, -eye(m), -2*eye(m), csr_matrix((m, 1))])
            last = csr_matrix(np.r_[np.ones(n), np.zeros(2*m), -2])
            system = vstack([rows1, last], format="csc")
            goal = np.r_[np.zeros(m), 1]
            sub = milp(w, integrality=1,
                       bounds=Bounds(0, np.r_[np.ones(n+m), np.full(m, q//2), n//2]),
                       constraints=LinearConstraint(system, goal, goal),
                       options={"time_limit": 3., "mip_rel_gap": 1.e-6})
            if sub.x is None or sub.fun >= .999999:
                break
            found = [np.flatnonzero(sub.x[:n] > .5).tolist()]
        for cut in found[:24]:
            answer.append(cut)
            rows.append(np.asarray(by_object[cut].sum(axis=0)).ravel()//2)
            rhs.append(len(cut)//2)
    return answer


def tree(items, n, q, cap, scale, refs, max_lp=5000, tries=8, hint=None):
    """Build terminal multipliers on a reduced set of q-tuples."""
    m = len(items)
    ids = np.asarray([group for _, group in items])
    costs = np.asarray([log(c/scale) for c, _ in items])
    goal = log(cap/scale)
    mat = csc_matrix((np.ones(q*m), ids.ravel(), np.arange(0, q*(m+1), q)), shape=(n, m))
    A = hstack([mat, eye(n, format="csc")], format="csc")
    obj = np.r_[costs, np.ones(n)*(2+goal)]
    subsets = hint["subsets"] if hint else odd_subsets(mat, costs, ids, n, q)
    rhs = ub = C = None
    if subsets:
        by_label = mat.tocsr()
        C = np.asarray([np.asarray(by_label[cut].sum(axis=0)).ravel()//2 for cut in subsets])
        ub = hstack([csr_matrix(C), csr_matrix((len(C), n))], format="csc")
        rhs = np.asarray([len(cut)//2 for cut in subsets])
    queries = 0

    def lp(active):
        nonlocal queries
        queries += 1
        insist(queries <= max_lp, "pair-branch LP budget reached")
        mask = np.r_[active, np.ones(n, dtype=bool)]
        result = linprog(obj[mask], A_eq=A[:, mask], b_eq=np.ones(n),
                         A_ub=ub[:, mask] if subsets else None, b_ub=rhs,
                         method="highs", options=LP)
        insist(result.success, "branch LP failed")
        return result

    def leaf(result, active):
        a, b = result.eqlin.marginals, np.minimum(0., result.ineqlin.marginals)
        error = mat[:, active].T@a-costs[active]
        if subsets:
            error += C[:, active].T@b
        slack = max(0., np.max(error, initial=0.))/q+2.e-13
        val = dict(weights=[int(exp(x-slack)*DEN) for x in a],
                   penalties=[[j, min(DEN, int(exp(t)*DEN))] for j, t in enumerate(b) if t < 0])
        temp = dict(denominator=DEN, subsets=subsets, tree=val)
        try:
            cover_check.branch_prices([items[i] for i in np.flatnonzero(active)],
                                      n, q, cap, scale, refs, 2000, temp)
        except (cover_check.Limit, ValueError):
            return None
        return val

    def children(active, i, j):
        count = (ids == i).any(1).astype(int)+(ids == j).any(1)
        return active & (count != 1), active & (count != 2)

    def explore(active, result, guide):
        if result.fun >= goal-5.e-8 or isinstance(guide, dict):
            terminal = leaf(result, active)
            if terminal is not None:
                return terminal
        if isinstance(guide, list):
            i, j, first, second = guide
            left, right = children(active, i, j)
            return [i, j, explore(left, lp(left), first), explore(right, lp(right), second)]

        # Strong branching on pairs with fractional co-occurrence.
        sel = np.flatnonzero(result.x[:-n] > 1.e-8)
        x, groups = result.x[sel], ids[np.flatnonzero(active)[sel]]
        freq = np.zeros((n, n))
        for i, j in combinations(range(q), 2):
            np.add.at(freq, (groups[:, i], groups[:, j]), x)
        priority = np.minimum(freq, 1-freq)
        for family in refs or ():
            for block in family:
                labels = [i for i in range(n) if block & (1 << i)]
                priority[np.ix_(labels, labels)] *= .01
        best = None
        for idx in np.argsort(-priority.ravel())[:tries]:
            i, j = map(int, np.unravel_index(idx, priority.shape))
            if priority[i, j] < 1.e-9:
                break
            left, right = children(active, i, j)
            a, b = lp(left), lp(right)
            gains = [min(y.fun, goal+1.e-7)-result.fun for y in (a, b)]
            strength = .7*min(gains)+.3*max(gains)
            if best is None or strength > best[0]:
                best = strength, i, j, left, right, a, b
        insist(best is not None, "unresolved integral alternative, improve the incumbent or probes")
        _, i, j, left, right, a, b = best
        return [i, j, explore(left, a, None), explore(right, b, None)]

    active = np.ones(m, dtype=bool)
    proof = explore(active, lp(active), hint["tree"] if hint else None)
    return dict(denominator=DEN, subsets=subsets, tree=proof)


def strengthen(inp, checkpoint, max_lp=5000, hint=None, delta=Q(0)):
    """Seek a proof for the incumbent, or a relative squared gap delta."""
    result = cover_check.verify(inp, checkpoint)
    k, q, _ = check.target(inp)
    n = k*q
    direct = checkpoint["direct"]
    scale = checkpoint["scale"]
    insist(checkpoint["grid"] == cover.GRID and delta >= 0, "grid or delta")
    if result["optimal"] or result["ratio_squared"] <= 1+delta:
        return checkpoint
    pts = check.root_list(check.polynomial(direct["polynomial"]), direct["roots"])
    groups, base, low, probes = cover.tuples(pts, n, q)
    prices = checkpoint["prices"]
    den = [prod(prices[i] for i in group) for group in groups]
    cap = ceil(scale*result["upper"]/((1+delta)*result["dual"]))
    items = [(x*scale//u, g) for g, x, u in zip(groups, low, den) if x*scale < cap*u]
    insist(all(c >= scale for c, _ in items), "recomputed probes too weak for saved prices")
    selected = cover_check.references(direct, q, pts) if not delta else None
    refinement = tree(items, n, q, cap, scale, selected, max_lp=max_lp, hint=hint)
    sparse = [[i, t] for i, (x, u, t, m) in enumerate(zip(base, den, probes, low))
              if x*scale < cap*u and x < m]
    improved = dict(checkpoint, threshold=cap, probes=sparse, exclude_selected=not delta,
                    refinement=refinement)
    out = cover_check.verify(inp, improved)
    insist(out["ratio_squared"] <= 1+delta, "did not attain requested bound")
    return improved


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    ap.add_argument("checkpoint", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--guide", type=Path, help="reuse the subsets and branching pairs")
    ap.add_argument("--max-lp", type=int, default=5000)
    ap.add_argument("--delta", default="0")
    args = ap.parse_args()
    protected = [p.resolve() for p in (args.input, args.checkpoint, args.guide) if p]
    insist(args.output.resolve() not in protected, "protect inputs")
    data = load(args.input)
    hint = load(args.guide)["refinement"] if args.guide else None
    final = strengthen(data, load(args.checkpoint), args.max_lp, hint, Q(args.delta))
    save(args.output, final)
    verdict = cover_check.verify(data, load(args.output))
    print(args.output, verdict["optimal"], float(verdict["ratio_squared"]),
          verdict["branch_nodes"], verdict["visits"])
