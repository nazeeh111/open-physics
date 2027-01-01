"""An edge incidence identity for boundaries of three-dimensional contacts."""
from collections import Counter
from itertools import combinations

from reduce import charts, manifold_case, survivors


def inspect(live, edges):
    assert len(live) == 72
    charge = {}
    types = {}
    for x in live:
        if x.n != 12:
            continue
        d = x.dodeca
        graph = x.sphere.N
        incident = {i: sum(k in graph[j] for j, k in combinations(graph[i] & d, 2))
                    for i in d}
        if not any(incident.values()) or len(d) == 12:
            continue
        assert all(1 <= n <= 5 for n in incident.values())
        # Each interior edge has its full five-cycle.
        degree = sum(n < 5 for n in incident.values())
        single = {i for i, n in incident.items() if n == 1}
        assert degree in {4, 6, 7, 8}
        signs = {}
        if degree in {4, 7}:
            assert len(single) == 2
            signs = dict.fromkeys(single, 1)
        elif degree == 8:
            assert len(single) == 2
            signs = dict.fromkeys(single, -1)
        elif len(single) == 3:
            signs = dict.fromkeys(single, 1)
        elif x.name == "12-01235b":
            assert single == {4, 9}
            signs = {4: 1, 9: -1}
        else:
            assert not single or x.name == "12-012345"
            signs = dict.fromkeys(single, 0)
        assert all(signs[g[i]] == a for i, a in signs.items() for g in x.group)
        types[x] = degree, len(single)
        charge.update({(x, i): a for i, a in signs.items()})
    checked = 0
    for (x, i), a in charge.items():
        for y, I, _ in edges[x, i]:
            assert charge[y, I] == -a
            checked += 1
    print("Boundary (degree, single-tetrahedron edges) by chart",
          dict(sorted((x.name, a) for x, a in types.items())))
    print("Opposite endpoint signs on", checked, "records in the 72-chart manifold case.")


def check():
    inspect(*survivors([x for x in charts() if manifold_case(x, ())], forbid_pair=True))


if __name__ == "__main__":
    check()
