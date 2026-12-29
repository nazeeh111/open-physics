"""Rebuild the six-row example with independent continuous checks."""

from fractions import Fraction as Q
from itertools import combinations

from counts_data import dump, need
from tri_oracle import Oracle, log_interval
from triangle import solve
from triangle_check import verify


def enclosure(interval, scale, places=6):
    """Outward rounded decimal numerators with a common denominator 10**places."""
    base = 10**places
    a, b = interval
    return [a * base // scale, -((-b * base) // scale)]


def six():
    p = dict(k=5, q=4, quadratics=[["-1/4", 0, 8], ["3/2", "1/5", 8], ["-3/2", 0, 4]])
    stats = {}
    proof = solve(p, 48, stats=stats)
    report = verify(p, proof, bits=48, exact=True)
    need(
        report["row_norms"] == 6 and report["criterion"] == "exact", "six exact checks expected"
    )
    tri = [(1, 2), (2, 1), (3, 1)]

    def row(u):
        return (*u, 4 - sum(u))

    mult = {row(u): t for u, t in zip(tri, [3, 1, 1], strict=True)}
    need({tuple(v["counts"]): v["times"] for v in report["rows"]} == mult, "table changed")
    groups = [row(tri[0])] * 3 + [row(tri[1]), row(tri[2])]
    ref = Oracle(p, 112)
    test = ref.audit(groups)
    need(test["exact"], "independent minimum unresolved")
    points = set(tri)
    flips = []
    for x, y in combinations(tri, 2):
        z = next(u for u in tri if u not in (x, y))
        w = tuple(a + b - c for a, b, c in zip(x, y, z, strict=True))
        points.add(w)
        flips.append((x, y, z, w))
    f = {u: log_interval(ref.costs[row(u)], 112) for u in points}

    def show(pair):
        return enclosure(pair, 1)

    for u in tri:
        slot = next(v for v in report["rows"] if tuple(v["counts"]) == row(u))
        a, b = slot["log_norm"]
        den = 1 << report["log_K"]["denominator_power"]
        need(Q(a, den) <= f[u][0] <= f[u][1] <= Q(b, den), "row interval")
    changes = {}
    for x, y, z, w in flips:
        difference = tuple(f[w][j] + f[z][j] - f[x][1 - j] - f[y][1 - j] for j in (0, 1))
        need(difference[0] > 0, "reflection failed")
        changes[str(w)] = show(difference)
    return dict(
        input=p,
        certificate=proof,
        stats=stats,
        reader_rows=report["row_norms"],
        scale=1000000,
        row_logs={str(u): show(f[u]) for u in sorted(f)},
        gains_by_reflection=changes,
        log_cost=show(log_interval(test["minimum"], 112)),
        tables=test["tables"],
        labeled=test["labeled_tables"],
    )


if __name__ == "__main__":
    print(dump(six()), end="")
