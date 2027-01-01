"""Export the two wheel tilings, one matched walk and all profile counts.

From the Kelvin root run KELVIN_PYTHON=.venv/bin/python ./run visual/wheels.py.
The areas come from investigations/alternates/areas.txt. Replay check.py there
to verify them. This display export recomputes the incidence comparison.
"""
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'investigations' / 'alternates'
sys.path.insert(0, str(SOURCE))
import comparison
import profiles
from wheel import wheels, sites

MODES = ('align', 'shift')
ROOT = 352  # An edge between two outer triangles, halfway between wheel rows.
ZERO = (0, 0, 0)


def tiling():
    """Common wheel geometry and the two period lattices, in tile units."""
    fills = {}
    layouts = []
    for name in MODES:
        periods, tiles = wheels(name)
        centers = []
        assert len(tiles) == 80
        for k in range(0, len(tiles), 20):
            center = tiles[k][1][0]
            form = int(tiles[k][1][1][1] - center[1] > 0.25)
            centers.append([*center.round(8), form])
            assert ''.join(t[0] for t in tiles[k:k+20]) == 'IBO' * 6 + 'GG'
            fill = [np.round(p - center, 8).tolist() for _, p in tiles[k:k+18]]
            assert fills.setdefault(form, fill) == fill
        assert [c[2] for c in centers] == [1, 0, 0, 0]
        layouts.append(dict(periods=periods.round(8).tolist(), centers=centers))
    # Both rotations have exactly the same twelve boundary vertices.
    def rim(fill):
        return {tuple(x) for polygon in fill for x in polygon if np.linalg.norm(x) > 1.5}
    assert len(rim(fills[0])) == 12 and rim(fills[0]) == rim(fills[1])
    return [fills[0], fills[1]], layouts


def walk(mode, graph, doc):
    """Find one shortest walk through the lifted cells, then project its sites."""
    degree, rows = graph
    assert Counter(degree) == {12: 132, 14: 200, 15: 56}
    frontier = seen = {(ROOT, ZERO)}
    shell = []
    # Consecutive sites on one projected line. The first crossing goes up
    # half a tile and the second comes back down.
    route = [ROOT, 234, 150, 65 if mode == 'align' else 29]
    for i, j in zip(route, route[1:]):
        assert any(t == j and w == ZERO for _, _, t, _, w in rows[i])
        frontier = {(v, profiles.add(t, w)) for u, t in frontier
                    for _, _, v, _, w in rows[u]} - seen
        assert (j, ZERO) in frontier
        seen = seen | frontier
        shell.append([sum(degree[v] == d for v, _ in frontier) for d in (12, 14, 15)])
    assert list(map(sum, shell)) == [12, 48, 106]
    assert [degree[i] for i in route[:3]] == [12, 14, 15]
    assert degree[route[-1]] == (14 if mode == 'align' else 15)
    # Undo the affine strain and common dilation of the archive. Check every
    # site against the tile generator before projecting the chosen path.
    X, L, _ = sites(mode)
    Q = np.asarray(doc['sites']) @ np.linalg.inv(doc['periods']) @ L
    assert np.max(abs(Q - X)) < 1e-9
    points = Q[route] / L[2, 2]
    if mode == 'align':
        points -= L[0] / L[2, 2]
    assert np.max(abs(points[:, 0])) < 1e-8
    assert np.max(abs(points[:, 2] - [0, .25, 0, 0])) < 1e-8
    return dict(path=[[*p.round(8), degree[i]] for p, i in zip(points, route)], shells=shell)


def distributions(graphs):
    """Put each profile in the same column in both charts. Cancel exact matches."""
    counts = []
    for k, (missing, colors) in enumerate(profiles.refinement(graphs, 3), 1):
        signatures = [[tuple(sorted(row)) for row in group] for group in colors]
        if k == 2:
            # Check the complete oriented two-step neighborhood, including all
            # internal identifications. Also check our illustrative root pair.
            exact = []
            for graph, group in zip(graphs, colors):
                setup = profiles.layout(graph)
                def best(i, row):
                    least = min(row)
                    return min(profiles.ball(graph, setup, i, a, 2)
                               for a, value in enumerate(row) if value == least)
                exact.append([best(i, row) for i, row in enumerate(group)])
            assert Counter(exact[0]) == Counter(exact[1])
            assert exact[0][ROOT] == exact[1][ROOT]
            signatures = exact
        if k == 3:
            assert signatures[1][ROOT] not in signatures[0]
        a, b = map(Counter, signatures)
        assert sum(a.values()) == sum(b.values()) == 388
        assert (len(a), len(b), missing) == [(8, 8, 0), (16, 16, 0), (30, 32, 6)][k-1]
        assert sum((a - b).values()) == missing
        columns = [(a[key], b[key]) for key in a.keys() | b.keys()]
        counts.append(sorted(columns, key=lambda x: (x[0] != x[1], -max(x), -x[0])))
    return counts


def export():
    fills, plans = tiling()
    records = comparison.load(SOURCE / 'areas.txt')
    graphs = []
    for name, plan in zip(MODES, plans):
        path = SOURCE / (name + '.json.gz')
        graph = profiles.network(path)
        doc = json.loads(gzip.decompress(path.read_bytes()))
        graphs.append(graph)
        plan.update(walk(name, graph, doc))
        plan['area'] = records[name]['area']
        assert records[name]['cells'] == len(doc['sites']) == 388
        assert records[name]['faces'] == len(doc['faces']) == 2612
    assert plans[0]['path'][:3] == plans[1]['path'][:3]
    assert plans[0]['shells'][:2] == plans[1]['shells'][:2]
    assert [p['shells'][2] for p in plans] == [[20, 65, 21], [20, 64, 22]]
    assert plans[0]['area'][1] < plans[1]['area'][0]
    return dict(fills=fills, plans=plans, counts=distributions(graphs))


if __name__ == '__main__':
    data = export()
    (HERE / 'wheels.json').write_text(json.dumps(data, separators=(',', ':')))
