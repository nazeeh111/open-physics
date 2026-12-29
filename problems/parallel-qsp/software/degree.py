"""Find and certify a prescribed-degree split of T_m(x)^(2p).

Restartable lexicographic search. Only the independent checker can
promote a search checkpoint to a completed certificate.
"""

from argparse import ArgumentParser
from itertools import pairwise
from math import isqrt
from pathlib import Path

from cheb_power import evaluate, propose
from cheb_power_check import sample_score, samples
from degree_check import assignment, check, fixed, parameters, report
from solve import save
from verify import integer, read, require


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def propose_directions(rows, precision):
    """Rounded reverse Gram-Schmidt on the last-column differences."""
    n, scale = len(rows), 1 << precision
    basis = []
    for i in range(n - 3, -1, -1):
        col = [l[i] - l[-1] for _, l in rows]
        total = sum(col)
        v = [(n * x - total) * scale**2 for x in col]
        for q in basis:
            c = n * dot(q, col)
            v = [x - c * y for x, y in zip(v, q)]
        norm = isqrt(dot(v, v))
        require(norm > 0, "increase precision for singular direction")
        q = [(scale * x + norm // 2) // norm for x in v]
        q[-1] -= sum(q)
        require(dot(q, col) > 0, "increase precision for pivot")
        basis.append(q)
    return basis[::-1]


def canonical(w, d):
    small = min(w, w[::-1])
    if d:
        return small
    flip = tuple(-t for t in w)
    return min(small, flip, flip[::-1])


def initial_words(m, p, d):
    """Rounded cumulative counts, and clipped triangular patterns for d=1."""
    count = (m * p + d) // 2
    for shift in range(m):
        level = [(k * count + shift) // m for k in range(m + 1)]
        yield tuple(2 * (b - a) - p for a, b in pairwise(level))
    if d == 1 and m % 2:
        for h in range(1, min(p, m) + 1, 2):
            w = tuple((-1) ** i * min(2 * i + 1, 2 * (m - i) - 1, h) for i in range(m))
            total = sum(w)
            if abs(total) == 1:
                yield tuple(total * u for u in w)
    if d == 0 and p % 2:
        if p >= m - 1:
            start = tuple((-1) ** j * (2 * j + 1) for j in range(m // 2))
            yield start + tuple(-x for x in reversed(start))
        yield tuple(1 if j % 4 in (0, 3) else -1 for j in range(m))


def seed(spec, accuracy):
    m, p, d = parameters(spec)
    ticks = max(64, accuracy) + (m * p).bit_length()
    bits = ticks + 2 * m.bit_length() + 48
    c, grid = propose(m, bits)
    rows = samples(c, grid, bits, ticks, p)
    guesses = {canonical(w, d) for w in initial_words(m, p, d)}
    winner = min(guesses, key=lambda w: (sample_score(rows, w), w))
    price, xs, _ = evaluate(c, p, winner, bits, ticks)
    # At low powers the grid can strongly favor a split with very high
    # peaks between samples. Also test the mildest differences there.
    mild = min(guesses, key=lambda w: (max(map(abs, w)), sample_score(rows, w), w))
    if mild != winner and sample_score(rows, mild) < price:
        alternate, points, _ = evaluate(c, p, mild, bits, ticks)
        if alternate < price:
            winner, xs = mild, points
    return {
        "format": "pqsp-prescribed-1",
        "input": spec,
        "stage": "open",
        "centers": c,
        "grid": grid,
        "ticks": ticks,
        "bits": bits,
        "best": list(winner),
        "peaks": xs,
        "cuts": [],
        "next": [],
        "tested": 0,
        "directions": propose_directions(rows, ticks + 12),
    }


def tables(rows, p, d, qs):
    """The exact pruning thresholds, evaluated before the traversal."""
    n = len(rows)
    require(len(qs) == n - 2, "wrong number of directions")
    radii = [0] * n
    mat = [[0] * n for _ in range(n)]
    data = []
    for i, q in enumerate(qs):
        require(
            len(q) == n and all(type(t) is int for t in q) and sum(q) == 0,
            "invalid direction",
        )
        a = [
            sum(x * (r[j] - r[-1]) for (_, r), x in zip(rows, q)) for j in range(n - 2)
        ]
        require(a[i] > 0, "nonpositive pivot")
        shift = d * sum(x * r[-1] for (_, r), x in zip(rows, q))
        tail = p * sum(abs(x) for x in a[i + 1 :])
        for j, t in enumerate(q):
            radii[j] += abs(t) * tail
            mat[j] = [x + t * y for x, y in zip(mat[j], q)]
        norms = [[sum(abs(x - y) for x, y in zip(r, s)) // 2 for s in mat] for r in mat]
        data.append(
            (a[:i], a[i], shift, tail, sum(map(abs, q)) // 2, norms, tuple(radii))
        )
    return data


def feasible(values, threshold, errors, width):
    """Usually the two extreme rows suffice to reject a branch."""
    top, bot = max(values), min(values)
    a, b = values.index(top), values.index(bot)
    if top - bot > threshold[a][b] * width + errors[a] + errors[b]:
        return False
    for j, r in enumerate(values):
        line = threshold[j]
        for k in range(j):
            if abs(r - values[k]) > line[k] * width + errors[j] + errors[k]:
                return False
    return True


def traverse(doc, spec, budget):
    """Use an untrusted position to resume. Completion is checked from scratch."""
    m, p, d = parameters(spec)
    best, _, ceiling = fixed(doc, spec)
    ticks, bits = doc["ticks"], doc["bits"]
    c, grid, qs = doc["centers"], doc["grid"], doc["directions"]
    require(len(grid) == m + 1, "sample count")
    rows = samples(c, grid, bits, ticks, p)
    minimum = 2 * min(g for g, _ in rows)
    data = tables(rows, p, d, qs)
    cursor = tuple(doc["next"])
    require(
        len(cursor) < m
        and all(abs(integer(x)) <= p and (x - p) % 2 == 0 for x in cursor),
        "invalid resume position",
    )
    cuts = {assignment(s, m, p, d): (x, y) for s, x, y in doc["cuts"]}
    used = 0
    doc["next"] = []

    def test(w):
        nonlocal best, ceiling
        if w != canonical(w, d) or w == best or sample_score(rows, w) >= ceiling:
            return
        upper, xs, pair = evaluate(c, p, w, bits, ticks)
        if upper < ceiling:
            if sample_score(rows, best) < upper:
                cuts[best] = evaluate(c, p, best, bits, ticks)[2]
            best, ceiling = w, upper
            doc.update(best=list(w), peaks=xs)
        else:
            cuts[w] = pair

    def walk(word, remaining, y):
        nonlocal used
        i = len(word)
        prior, pivot, b, err, norm, norms, radii = data[i]
        b += dot(prior, word)
        allowance = (ceiling - minimum) * norm + err
        residual_bound = p * (m - i - 1)
        lower = max(-p, remaining - residual_bound, -((b + allowance) // pivot))
        upper = min(p, remaining + residual_bound, (allowance - b) // pivot)
        for v in range(lower + (lower - p) % 2, upper + 1, 2):
            w = word + (v,)
            if w < cursor[: i + 1]:
                continue
            if not (len(cursor) > i + 1 and w == cursor[: i + 1]):
                if 0 <= budget <= used:
                    doc["next"] = list(w)
                    return False
                used += 1
            value = b + pivot * v
            projected = [t + value * r for t, r in zip(y, qs[i])]
            if not feasible(projected, norms, radii, ceiling - minimum):
                continue
            if i == m - 2:
                test(w + (remaining - v,))
            elif not walk(w, remaining - v, projected):
                return False
        return True

    complete = walk((), d, [0] * (m + 1))
    doc["tested"] = integer(doc["tested"], 0) + used
    doc["cuts"] = [
        [list(w), x, y]
        for w, (x, y) in sorted(cuts.items())
        if w != best and sample_score(rows, w) < ceiling
    ]
    if complete:
        doc["stage"] = "complete"
        del doc["next"], doc["tested"]


def run(spec, path, *, resume=False, nodes=-1, accuracy=72, limit=5000000, exact=True):
    path = Path(path)
    if resume:
        doc = read(path)
        outcome = check(doc, spec, limit, partial=True, exact=exact)
    else:
        require(not path.exists(), "choose a new proof path or resume")
        doc = seed(spec, accuracy)
        outcome = check(doc, spec, limit, partial=True)
        save(doc, path)
    if nodes == 0 or doc["stage"] != "open":
        return outcome
    traverse(doc, spec, nodes)
    outcome = check(doc, spec, limit, partial=True, exact=exact)
    save(doc, path)
    return outcome


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--nodes", type=int, default=-1)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--accuracy", type=int, default=72)
    parser.add_argument("--limit", type=int, default=5000000)
    parser.add_argument("--interval", action="store_true")
    args = parser.parse_args()
    report(
        run(
            read(args.input),
            args.proof,
            resume=args.resume,
            nodes=args.nodes,
            accuracy=args.accuracy,
            limit=args.limit,
            exact=not args.interval,
        )
    )
