"""Check root prices and branch bounds for products with any local degree.

The price verifier uses integer operations, a partition of all remaining
indices and explicitly checked rational probes. No LP, MIP, NumPy, search
log or floating-point optimizers are trusted. Replays are deterministic.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from pathlib import Path
import check
from check import insist, load, nat


class Limit(Exception):
    """The replay budget was insufficient. There is no proof in this case."""


def covers(items, n, q, target, scale, chosen, budget):
    """Rule out every residual exact cover of product below target/scale.

    Costs are in integral units of 1/scale, rounded down by the caller.
    A reference is a family of rows in which every complete cover is at
    least as expensive as the incumbent. Keep all still eligible reference
    families as part of the memo key.
    """
    choices = [[] for _ in range(n)]
    for cost, row in items:
        mask = sum(1 << i for i in row)
        for i in row:
            choices[i].append((cost, mask))
    for rows in choices:
        rows.sort()
    memo = {}
    visited = 0

    def visit(mask, bound, same):
        nonlocal visited
        if bound <= scale:
            return True
        if not mask:
            return bool(same)
        if any(mask & group == mask for ref in same for group in ref):
            # All possible remaining rows belong to a common class.
            return True
        key = mask, same
        if memo.get(key, 0) >= bound:
            return True
        visited += 1
        if visited > budget:
            raise Limit("branch limit reached")
        # Force the least flexible remaining object. Every full cover
        # must contain one of the resulting rows.
        active = mask
        branch = None
        while active:
            bit = active & -active
            active ^= bit
            possible = []
            for c, group in choices[bit.bit_length()-1]:
                if c >= bound:
                    break
                if group & mask == group:
                    possible.append((c, group))
                    if branch is not None and len(possible) >= len(branch):
                        break
            if not possible:
                memo[key] = bound
                return True
            if branch is None or len(possible) < len(branch):
                branch = possible
        for c, group in branch:
            if not visit(mask ^ group, (bound*scale+c-1)//c,
                         tuple(s for s in same if any(group & u == group for u in s))):
                return False
        memo[key] = bound
        return True

    outcome = visit((1 << n)-1, target, chosen or ())
    return outcome, visited


def nonnegative(p):
    """A sufficient rational Bernstein test by midpoint subdivision."""
    a, b = check.controls(p)
    stack = [([Q(x, b) for x in a], 10)]
    while stack:
        row, depth = stack.pop()
        if min(row) >= 0:
            continue
        if min(row[0], row[-1]) < 0 or not depth:
            return False
        left, right = [], []
        while row:
            left.append(row[0])
            right.append(row[-1])
            row = [(x+y)/2 for x, y in zip(row, row[1:])]
        stack.extend(((left, depth-1), (right[::-1], depth-1)))
    return True


def endpoint(pts, indices):
    if not indices:
        return 1
    p, error = check.center_data(pts, indices)
    for side in (-1, 1):
        # Lower-enclose (p(side)-p(x))/(1-side*x). Dividing each monomial
        # difference increases its coefficient sum at most deg(p)-fold.
        d = len(p)-1
        quotient = [sum(p[j]*side**(j+i) for j in range(i+1, d+1)) for i in range(d)]
        quotient[0] -= d*error
        if nonnegative(quotient):
            return side
    return None


def composed(direct, pts, q):
    """Recognize ordered simple Chebyshev objects by a coefficient identity."""
    n = len(pts)
    if not n or n % q or len(direct["roots"]) != 1 or direct["roots"][0]["multiplicity"] != 2:
        return None
    if any(y for x, y, r in pts) or any(x+r >= u-t for (x, _, r), (u, _, t)
                                       in zip(pts, pts[1:])):
        return None
    a, b = [1], [0, 1]
    for _ in range(1, n):
        a, b = b, check.plus([0]+[2*z for z in b], [-z for z in a])
    f = check.polynomial(direct["polynomial"])
    if check.multiply(b, b) != f:
        return None
    # The ith root in increasing order is -cos((2i+1)pi/(2n)).
    k = n//q
    return [min(i % (2*k), 2*k-1-i % (2*k)) for i in range(n)]


def references(direct, q, pts):
    """Exempt regroupings inside classes certified at a common endpoint.

    Every such partition has cost at least that of the incumbent. For
    symmetric isolating intervals in a single even real layer, reversal
    of the indices sends all true roots to their negatives. The complete
    reflected family is then also eligible, independently of the first.
    """
    groups = direct["bins"][direct["choice"]]
    n = len(pts)
    indices = composed(direct, pts, q)
    classes = {}
    dummy = n
    for j, row in enumerate(groups):
        if (indices is not None and len(row) == q and q % 2
                and len({indices[i] for i in row}) == 1):
            # A whole preimage of one value under the odd T_q has its
            # maximum distance at the endpoint of opposite sign.
            side = 1 if 2*indices[row[0]]+1 <= n//q else -1
        else:
            side = endpoint(pts, row)
        name = side if side is not None else ("fixed", j)
        end = dummy+q-len(row)
        classes.setdefault(name, []).extend(list(row)+list(range(dummy, end)))
        dummy = end

    def masks(mapper):
        return frozenset(sum(1 << mapper(i) for i in row) for row in classes.values())

    first = masks(lambda i: i)
    if len(direct["roots"]) == 1:
        layer = direct["roots"][0]
        if (layer["multiplicity"] == 2 and all(not a for a in layer["f"][1::2])
                and all(y == 0 for x, y, r in pts)
                and all((-x, y, r) == other for (x, y, r), other in zip(pts, reversed(pts)))):
            rev = masks(lambda i: n-1-i if i < n else i)
            if rev != first:
                return first, rev
    return (first,)


def branch_prices(items, n, q, target, scale, selected, budget, refinement):
    """Check pair branching and integral subset inequalities on surviving rows.

    Each leaf supplies new positive object prices a_i/d and cut prices
    0 < b_S/d <= 1. A complete cover hits cut S with total exponent at
    most floor(|S|/2). Thus their product with that exponent gives a lower
    bound, even when no feasible solution uses every cut to equality.
    """
    cuts = []
    den = nat(refinement["denominator"], 1)
    for seq in refinement["subsets"]:
        insist(type(seq) is list and len(seq) == len(set(seq)) and
               all(nat(i) < n for i in seq), "invalid subset")
        cuts.append(sum(1 << i for i in seq))
    nodes = visits = 0

    def visit(active, node):
        nonlocal nodes, visits
        nodes += 1
        if nodes+visits > budget:
            raise Limit("price tree limit")
        if isinstance(node, list):
            i, j, left, right = node
            insist(nat(i) < nat(j) < n, "invalid branching pair")
            pair = (1 << i)+(1 << j)
            visit([r for r in active if (r[2] & pair).bit_count() != 1], left)
            visit([r for r in active if (r[2] & pair).bit_count() != 2], right)
            return
        weights = [nat(x, 1) for x in node["weights"]]
        insist(len(weights) == n, "leaf price count")
        penalties = []
        for j, x in node["penalties"]:
            insist(nat(j) < len(cuts) and nat(x, 1) <= den, "invalid penalty")
            penalties.append((cuts[j], x))
        # Duplicate cuts are harmless. Treat each entry as a separate bound.
        a = prod(weights)
        b = den**n
        for subset, x in penalties:
            r = subset.bit_count()//2
            a *= x**r
            b *= den**r
        needed = (target*b+a-1)//a
        small = []
        for score, row, mask in active:
            num = prod(weights[i] for i in row)
            div = den**q
            for subset, x in penalties:
                r = (mask & subset).bit_count()//2
                if r:
                    num *= x**r
                    div *= den**r
            cost = (score*div)//num
            insist(cost >= scale, "invalid terminal price")
            if cost < needed:
                small.append((cost, row))
        if needed > scale:
            sound, count = covers(small, n, q, needed, scale, selected, budget-nodes-visits)
            insist(sound, "unproved price-tree leaf")
            visits += count

    visit([(c, g, sum(1 << i for i in g)) for c, g in items], refinement["tree"])
    return nodes, visits


def verify(inp, proof, budget=1000000):
    insist(proof["format"] == "cover-1", "format")
    direct = proof["direct"]
    result = check.verify(inp, direct)
    insist(direct["kind"] == "product", "product required")
    k, q, _ = check.target(inp)
    n = k*q
    s = check.polynomial(direct["polynomial"], 2*n)
    pts = check.root_list(s, direct["roots"])
    g, scale = nat(proof["grid"], 1), nat(proof["scale"], 1)
    price = [nat(p, 1) for p in proof["prices"]]
    insist(len(price) == n, "price count")
    extra = {}
    size = comb(n, q)
    for idx, t in proof["probes"]:
        insist(nat(idx) < size and idx not in extra and type(t) is int and abs(t) <= g,
               "invalid probe")
        extra[idx] = t
    # Round the projections of each disk outwards onto an integer lattice.
    rects = []
    for x, y, r in pts:
        rects.append((int(((x-r)*g)//1), int(-((-(x+r)*g)//1)),
                      max(0, int(((y-r)*g)//1))**2))
    rects.extend([None]*(n-len(pts)))

    def floor(i, t):
        if rects[i] is None:
            return g*g
        a, b, v = rects[i]
        return max(a-t, t-b, 0)**2+v

    total = nat(proof["threshold"], scale)
    exempt = proof["exclude_selected"]
    insist(type(exempt) is bool, "exemption type")
    selected = references(direct, q, pts) if exempt else None
    candidates = []
    base = [[floor(i, t) for i in range(n)] for t in (-g, 0, g)]
    for index, row in enumerate(combinations(range(n), q)):
        denominator = prod(price[i] for i in row)
        score = max(prod(f[i] for i in row) for f in base)
        if index in extra:
            score = max(score, prod(floor(i, extra[index]) for i in row))
        insist(score >= denominator, "infeasible price on row "+str(index))
        cost = (score*scale)//denominator
        if cost < total:
            candidates.append((cost, row))
    branch_nodes = 0
    if "refinement" in proof:
        branch_nodes, visits = branch_prices(candidates, n, q, total, scale, selected,
                                             budget, proof["refinement"])
    else:
        outcome, visits = covers(candidates, n, q, total, scale, selected, budget)
        insist(outcome, "uncertified cover below threshold")
    dual = s[-1]*Q(prod(price), g**(2*n))
    lower = dual*Q(total, scale)
    lo, hi = result["amplitude"]
    if exempt:
        insist(lower >= hi, "excluded partition but competitors cheaper")
        lower = lo
    else:
        insist(lower <= hi, "inconsistent cover bound")
    lower = max(lower, result["response_norm"][0])
    return dict(upper=hi, lower=lower, dual=dual, selected_lower=lo,
                ratio_squared=1 if exempt else hi/lower,
                optimal=exempt or hi == lower,
                tuples=size, survivors=len(candidates), branch_nodes=branch_nodes,
                visits=visits, references=len(selected or ()),
                start_lower=result["alternatives"].get("start", (lo, hi))[0],
                start_upper=result["alternatives"].get("start", (lo, hi))[1],
                response=result["optimality_for"], choice=direct["choice"],
                bias=result["bias"], compiled=result["implemented"],
                rounding=result["rounding"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--nodes", type=int, default=1000000)
    opt = parser.parse_args()
    report = verify(load(opt.input), load(opt.proof), opt.nodes)
    for field, value in report.items():
        print(field, value if not isinstance(value, Q) else format(float(value), ".14g"))
