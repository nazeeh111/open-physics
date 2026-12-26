#!/usr/bin/env python3
"""Small two-thread search with reversible sets. The output proves achieved costs."""
import argparse
from pathlib import Path
from itertools import combinations, product
from types import SimpleNamespace

from algebra import isolate
from angular import proposed
from norms import Domain
from search import Proposals, canonical
from solve import save
from vandermonde import exchange
from verify import check, coefficients, read, require


def choices(data):
    """The deterministic shortlist, separate from the asymptotic enumeration."""
    n = data.n
    if not n:
        yield ()
        return
    d = lambda i, t: (data.z[i][0]-t*data.B)**2+data.z[i][1]**2
    pool = {i for t in (-1, 0, 1)
            for i in sorted(range(n), key=lambda i: (d(i, t), i))[:2]}
    pool.add(max(range(n), key=lambda i: data.z[i][1]))
    ids = sorted(pool)
    # Up to three independent singleton reversals for odd degree and four for even.
    for size in range(n % 2, min(len(ids), 4)+1, 2):
        for indices in combinations(ids, size):
            yield tuple((i,) for i in indices)
    # An odd set, interlaced in increasing order of real part.
    order = sorted(range(n), key=lambda i: (data.z[i], i))
    for size in (3, 5):
        if size > n:
            continue
        for start in sorted({0, (n-size)//2, n-size}):
            piece = tuple(order[start:start+size])
            if n % 2:
                yield (piece,)
            else:
                for other in ids:
                    if other not in piece:
                        yield (piece, (other,))


def candidates(data):
    """All responses to a fixed split of the complement use that same split."""
    seen = {}
    for pieces in choices(data):
        reserved = tuple(sorted(i for piece in pieces for i in piece))
        if reserved not in seen:
            rest = [i for i in range(data.n) if i not in reserved]
            if rest:
                sub = SimpleNamespace(n=len(rest), B=data.B,
                                      z=[data.z[i] for i in rest], witness=lambda a: a)
                pair = exchange(sub, 2)["witness"]
                seen[reserved] = [[rest[i] for i in g] for g in pair]
            else:
                seen[reserved] = [[], []]
        for flips in product(range(2), repeat=len(pieces)):
            bins = [g[:] for g in seen[reserved]]
            for flip, piece in zip(flips, pieces):
                for k, i in enumerate(piece):
                    bins[(flip+k) % 2].append(i)
            if abs(len(bins[0])-len(bins[1])) <= 1:
                yield canonical(bins)


def refine(grid, part, depth):
    """A bounded pass of two-bin descent with up to depth removals per bin."""
    a, b = map(list, part)
    for _ in range(len(a)+len(b)):
        left, right = map(grid.field, (a, b))
        best = max(left)+max(right)
        move = None
        for k in range(min(depth, len(a))+1):
            for l in range(min(depth, len(b))+1):
                if k+l == 0 or abs(len(a)-len(b)-2*(k-l)) > 1:
                    continue
                vals = [(s, grid.field(s)) for s in combinations(b, l)]
                for t in combinations(a, k):
                    d = grid.field(t)
                    la = [x-y for x, y in zip(left, d)]
                    ra = [x+y for x, y in zip(right, d)]
                    for u, changes in vals:
                        v = max(x+y for x, y in zip(la, changes))
                        v += max(x-y for x, y in zip(ra, changes))
                        if v < best - 1e-10:
                            best = v
                            move = t, u
        if move is None:
            break
        t, u = move
        a = sorted((set(a)-set(t)) | set(u))
        b = sorted((set(b)-set(u)) | set(t))
    return canonical((a, b))


def search(data):
    """Grid scores only propose candidates. Rank the finalists by continuous bounds."""
    n = data.n
    probe = Proposals(data, 2)
    unique = set(candidates(data))
    ranked = sorted(unique, key=lambda a: (round(probe.grid(a), 10), a))
    # The root coordinates used for angular ordering are approximate.
    # Huge or unresolved cases still have the rational exchange candidates.
    proposals = {"reserved": ranked[0]}
    try:
        z = [complex(x/data.B, y/data.B) for x, y in data.z]
        proposals["angles"] = canonical(proposed(z))
        proposals["cutoff"] = canonical(proposed(z, 1/max(1, n)))
    except (ValueError, OverflowError):
        pass
    starts = set(list(proposals.values()) + ranked[:4])
    improved = {canonical(probe.exchange(a)) for a in sorted(starts)}
    finalists = starts | improved
    select = lambda: min(finalists, key=lambda a: (data.score(a), a))
    best = select()
    proposals["single"] = best
    for d, cap in ((2, 48), (3, 24)):
        if n <= cap and data.score(best)*(1 << 20) > (
                (1 << 20)+1)*data.S*data.norm(tuple(range(n))).lo:
            finalists.add(refine(probe, best, d))
            best = select()
        proposals[f"depth{d}"] = best
    return best, proposals, (len(unique), len(finalists))


def certify(p, roots, accuracy=32):
    data = Domain(roots, accuracy)
    best, proposals, counts = search(data)
    job = dict(k=2, accuracy=accuracy, gap=1, best=data.witness(best),
               whole=data.norm(tuple(range(data.n))).report(),
               baselines={k: data.witness(a) for k, a in proposals.items()},
               order=list(range(data.n)), cuts=[], nodes=0, actions=[])
    doc = dict(format="pqsp-1", polynomial=list(map(str, p)), roots=roots, job=job)
    return doc, counts, check(doc, p, 2)


def seed_incumbent(doc, data):
    """Add feasible candidates before the existing exact search, preserving its tolerance."""
    job = doc["job"]
    require(job["k"] == 2 and not job["actions"] and "pool" not in job and "cover" not in job,
            "a fresh two-thread job is required")
    extra, _, _ = search(data)
    job["baselines"]["reserve"] = data.witness(extra)
    matched = canonical(job["baselines"]["exchange"]["bins"])
    grid = Proposals(data, 2)
    for depth, cap in ((2, 48), (3, 24)):
        if data.n <= cap and data.score(matched)*(1 << 20) > (
                (1 << 20)+1)*data.S*job["whole"][0]:
            matched = min((matched, refine(grid, matched, depth)),
                          key=lambda a: (data.score(a), a))
    job["baselines"]["matched"] = data.witness(matched)
    job["best"] = min([job["best"], job["baselines"]["reserve"],
                       job["baselines"]["matched"]], key=lambda a: data.score(a["bins"]))
    check(doc, doc["polynomial"], 2)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", help="integer or rational coefficient array, constant first")
    ap.add_argument("output", help="proof checked by verify.py")
    ap.add_argument("--bits", type=int, default=128)
    ap.add_argument("--accuracy", type=int, default=32)
    args = ap.parse_args()
    if Path(args.output).exists() or Path(args.input).resolve() == Path(args.output).resolve():
        ap.error("choose a fresh output file distinct from the input")
    p = coefficients(read(args.input))
    doc, counts, report = certify(p, isolate(p, args.bits), args.accuracy)
    save(doc, args.output)
    require(check(read(args.output), p, 2) == report, "readback disagreement")
    print("distinct reserve proposals, finalists:", counts)
    print("achieved K^2 interval:", report["achieved_squared"])


if __name__ == "__main__":
    main()
