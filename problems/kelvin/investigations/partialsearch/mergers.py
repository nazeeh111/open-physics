"""Exact flux test for giving the whole vertex footprint to one old label."""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify as cert
from stars import group, vertex

c = cert.c


def sides(z, endpoint):
    V = vertex(z, endpoint)
    first = min(tuple(x + y for x, y in zip(z[0], v)) for v in z[1 + endpoint])
    anchor = tuple(4 * (v // 4) for v in first)
    ai = c.sub(z[0], anchor)
    aj = tuple(x + y for x, y in zip(ai, z[1]))
    return V.index(ai), V.index(aj)


def sectors(entries):
    reps = {}
    for z in c.skeleton():
        V = vertex(z, 1)
        reps.setdefault(group(V), V)
    selected = {g: {} for g in reps}
    for j, (z, _, _) in enumerate(entries):
        for h in c.GROUP:
            t = c.move(h, z)
            signs = c.sign(*h[:2])
            for e in (1, 2):
                target = e if signs > 0 else 3 - e
                V = vertex(t, target)
                g = group(V)
                if V != reps[g]:
                    continue
                key = min(t, c.reverse(t))
                i, l = sides(t, target)
                selected[g].setdefault(key, (j, e, h, i, l))
    for group_rows in selected.values():
        assert len(group_rows) == 12
        pairs = sorted(tuple(sorted((i, j))) for _, _, _, i, j in group_rows.values())
        assert pairs == sorted([(i, j) for i in range(4) for j in range(i + 1, 4)] * 2)
    return reps, selected


def pieces(p, n, q, entries):
    result = {}
    for j, (z, _, B) in enumerate(entries):
        for e in (1, 2):
            rows = []
            for part in c.split(p, n):
                layer = 6 - min(t[e] for t in part) // 6
                if layer > 3:
                    continue
                assert layer >= 1 and (34, 1, 1) not in part
                X, J = c.geom(p, [B[t] for t in part])
                vector = tuple(c.integrate(10, a) / q**2 for a in J)
                upper = 0
                for k in c.exps(10):
                    v = tuple(a.get(c.idx(k), 0) for a in J)
                    upper += cert.root_bounds(F(c.dot(v, v)))[1] / c.multi(k)
                upper /= 132 * q**2
                first = c.integrate(16, c.pair(X, J)) / (3 * q**3)
                second = c.dot(vector, z[1]) / 6 - first
                assert first > 0 and second > 0
                rows.append((layer, vector, upper, first, second))
            assert len(rows) == 9
            result[j, e] = rows
    return result


def audit(g, level, V, sectors, rows):
    Z = [[0, 0, 0] for _ in V]
    cap = [0] * 4
    area = 0
    count = 0
    for face, e, h, i, j in sectors.values():
        for layer, vector, upper, first, second in rows[face, e]:
            if layer > level:
                continue
            oriented = c.ortho(h, vector)
            assert c.dot(oriented, c.sub(V[j], V[i])) > 0
            for m, x in enumerate(oriented):
                Z[i][m] += x
                Z[j][m] -= x
            area += upper
            cap[i] += first
            cap[j] += second
            count += 1
    assert count == 12 * level**2 and all(sum(t) == 0 for t in zip(*Z))
    assert sum(cap) < F(".092")
    twelve = [tuple(x % 4 for x in v) in c.O[:2] for v in V]
    area_min = [cert.root_bounds(c.dot(v, v))[0] for v in Z]
    raw = []
    adjusted = []
    for winner in range(4):
        lost = sum(v for i, v in enumerate(area_min) if i != winner)
        debit = sum(t for i, t in enumerate(cap) if not twelve[i] and twelve[winner])
        raw.append(lost / area - 1)
        adjusted.append((lost - F(".271") * debit) / area - 1)
    print(g, level, min(raw) * 10**6 // 1, min(adjusted) * 10**6 // 1, flush=True)
    assert min(raw) > F(".150135")
    return min(adjusted)


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    import json

    weights = json.loads((cert.HERE / "coefficients.json").read_text())["7"]
    a, b = cert.verify_forms([cert.form(i, weights) for i in range(8)])
    assert 0 < (a - b) / F(".999926") < F(".271")
    p, n, q, entries = c.build(cert.GRADE)
    assert p == n == 6
    reps, selected = sectors(entries)
    rows = pieces(p, n, q, entries)
    print("Vertex, depth, relative gain floor x 10^6, after volume debit")
    margins = [audit(g, k, reps[g], selected[g], rows) for g in "ABC" for k in (1, 2, 3)]
    assert min(margins) > F(".076")


if __name__ == "__main__":
    main()
