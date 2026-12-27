"""Add a compressed assignment and a Vandermonde assignment to a direct proof.

Accept an existing certificate as a checkpoint or solve from an input file.
Existing valid assignments are retained. Only the verified upper bounds
determine the selection. All threads still obey the originally supplied cap.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from itertools import combinations
from poly import save
from check import insist, load, verify, rational, individual, root_list, polynomial, target
from direct import block, key, compile_factors
from assign import proposals
from run import generate


def determinant_partition(pts, groups, q):
    """Exchange with the constant-factor stopping rule in the direct study.

    Squared distances are integers on one common grid. Dummy points are
    discarded only after termination. Return None if a coarse root enclosure
    would exceed the proxy error budget.
    """
    d = len(pts)
    if d <= q:
        return [list(range(d))], 0
    unit = 1 << (1024*q**3-1).bit_length()
    if any(r*unit > 1 for _, _, r in pts):
        return None
    den = (d+1)*unit
    proxy = [(round(x*unit)*(d+1)+i, round(y*unit)*(d+1))
             for i, (x, y, _) in enumerate(pts, 1)]
    bins = [list(row) for row in groups]
    for row in bins:
        while len(row) < q:
            row.append(len(proxy))
            proxy.append(((128*q+len(proxy)-d+1)*den, 0))
    insist(len(set(proxy)) == len(proxy), "proxy collision")
    dist = [[(x-u)**2+(y-v)**2 for u, v in proxy] for x, y in proxy]

    def factors(row):
        return [prod(line[j] for j in row if j != i) for i, line in enumerate(dist)]

    table = [factors(row) for row in bins]
    swaps = 0
    while True:
        change, top, bottom = None, 4, 1
        for a, b in combinations(range(len(bins)), 2):
            for i in bins[a]:
                for j in bins[b]:
                    num = table[a][j]*table[b][i]
                    div = table[a][i]*table[b][j]*dist[i][j]**2
                    if num*bottom > top*div:
                        change, top, bottom = (a, b, i, j), num, div
        if change is None:
            break
        a, b, i, j = change
        bins[a][bins[a].index(i)] = j
        bins[b][bins[b].index(j)] = i
        table[a], table[b] = factors(bins[a]), factors(bins[b])
        swaps += 1
    return [sorted(j for j in row if j < d) for row in bins], swaps


def improve(inp, checkpoint, bits=24):
    report = verify(inp, checkpoint)
    insist(checkpoint["kind"] == "product", "direct certificate required")
    k, q, _ = target(inp)
    s = polynomial(checkpoint["polynomial"], 2*k*q)
    pts = root_list(s, checkpoint["roots"])
    m = max(1, (len(pts)+q-1)//q)
    trials = dict(checkpoint["bins"])
    existing = {a: b[1] for a, b in report["alternatives"].items()}
    new = {}
    if m < k:
        if m == 1:
            new["pack-all"] = [list(range(len(pts)))]
        else:
            plans = proposals(pts, m, q, checkpoint["seed"], checkpoint["samples"])
            new.update({"pack-"+name: bins for name, bins in plans.items()})
    start = (new or trials).get("pack-snake" if m < k else "snake")
    if start is None:
        start = next(iter((new or trials).values()))
    result = determinant_partition(pts, start, q)
    if result is not None:
        assignment, swaps = result
        new["determinant"] = assignment
    else:
        swaps = None
    norms = dict(checkpoint["norms"])

    @lru_cache(maxsize=None)
    def upper(row):
        name = key(row)
        if name not in norms:
            _, hi, norms[name] = block(pts, row, bits)
            return hi
        return individual(pts, row, norms[name])[1]

    # Use original enclosures for checkpoint choices even when a separate
    # endpoint argument subsequently proved that a common maximum exists.
    if "common_maximum" in report:
        return checkpoint
    best = checkpoint["choice"]
    for name, gs in new.items():
        bins = sorted([sorted(t) for t in gs]+[[] for _ in range(k-m)])
        if name in trials:
            insist(trials[name] == bins, "checkpoint proposal has changed")
            continue
        trials[name] = bins
        existing[name] = s[-1]*prod(upper(tuple(row)) for row in bins)
        if existing[name] < existing[best]:
            best = name
    proof = dict(checkpoint)
    proof.pop("generation", None)
    proof.update(choice=best, norms=norms, bins=trials, improved=dict(active=m, swaps=swaps))
    if best != checkpoint["choice"]:
        proof["compiled"] = compile_factors(s, pts, trials[best])
    return proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--resume", type=Path)
    parser.add_argument("--method", choices=["exact", "carrier", "mesh"])
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    insist(args.input.resolve() != args.output.resolve(), "output equals input")
    inp = load(args.input)
    if args.resume:
        insist(args.resume.resolve() != args.output.resolve(), "protect the checkpoint")
        insist(args.method is None and not args.exhaustive, "checkpoint controls the mode")
        old = load(args.resume)
    else:
        old = generate(inp, args.method or "exact", exhaustive=args.exhaustive)
    old_cost = verify(inp, old)["amplitude"][1]
    proof = improve(inp, old)
    report = verify(inp, proof)
    insist(report["amplitude"][1] <= old_cost, "bound increased")
    save(args.output, proof)
    r = verify(inp, load(args.output))
    print(args.output.name, proof["choice"], "previous", float(old_cost),
          "current", float(r["amplitude"][1]), proof.get("improved", {}))


if __name__ == "__main__":
    main()
