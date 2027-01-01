"""Finite link restrictions outside A15.

All state spaces start from the explicit link spheres. All filters are
necessary conditions. No numerical optimizer or search transcript is used.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "adjacency"))
from contacts import charts, flags, pair, prune


def allowed(x):
    if x.n == 14:
        # The one-barrel criterion of the companion contacts paper.
        return len(x.spaced) <= 2
    # These four source matchings realize the four forbidden link shapes.
    if x.name not in {"12-0123465b", "12-012357", "12-0135", "12-013568"}:
        return True
    s = x.dodeca
    faces = {q for q in x.sphere.cycles if q[0] < q[1] < q[2] and set(q) <= s}
    edges = {pair(i, j) for i in s for j in x.sphere.N[i] & s}
    rest = {e for e in edges if not any(set(e) <= set(q) for q in faces)}
    if x.name == "12-0123465b":
        assert s == {7, 8, 9, 10}
        assert faces == {(7, 8, 9)} and rest == {(8, 10)}
    if x.name == "12-012357":
        assert s == {4, 6, 8, 9, 10, 11}
        assert faces == {(4, 6, 10), (6, 8, 10)} and rest == {(8, 9), (9, 11)}
    if x.name == "12-0135":
        # Build a disk by adjoining each triangle along one boundary edge.
        seq = [(2, 4, 10), (4, 6, 10), (6, 8, 10), (6, 7, 8), (7, 8, 9), (7, 9, 11)]
        assert faces == set(seq) and not rest and len(s) == 8
        disk = set(seq[0])
        boundary = set(combinations(seq[0], 2))
        for t in seq[1:]:
            edge = tuple(sorted(set(t) & disk))
            assert edge in boundary
            boundary.symmetric_difference_update(combinations(t, 2))
            disk.update(t)
        assert disk == s and len(boundary) == 8
    if x.name == "12-013568":
        assert len(s) == 6 and faces == {(2, 4, 10), (7, 9, 11)} and not rest
    return False


def manifold_case(x, absent=(4, 7)):
    if x.n == 14:
        # The one-barrel criterion of the companion contacts paper.
        return len(x.spaced) <= 2
    s = x.dodeca
    if not any(set(q) <= s for q in x.sphere.cycles):
        return True
    # A disk or sphere has connected vertex links with at least two
    # vertices. This necessary test suffices for the elimination.
    for i in s:
        ring = x.sphere.N[i] & s
        if len(ring) < 2:
            return False
        seen = {min(ring)}
        for _ in ring:
            seen.update({b for a in seen for b in x.sphere.N[a] & ring})
        if seen != ring:
            return False
    seen = {min(s)}
    for _ in s:
        seen.update({b for a in seen for b in x.sphere.N[a] & s})
    boundary = {pair(i, j) for i in s for j in x.sphere.N[i] & s
                if len(s & x.sphere.N[i] & x.sphere.N[j]) == 1}
    return seen == s and len(boundary) not in absent


def motif(x):
    if x.n == 12 and len(x.dodeca) in (2, 4) and all(
            len(x.sphere.N[i] & x.dodeca) == 1 for i in x.dodeca):
        return len(x.dodeca)
    return 0


def survivors(catalog, forbid_pair=False):
    types, triples, moves, rows = flags(catalog)
    if forbid_pair:
        marks = [motif(x) for x in types]
        rows = [({j for j in row if marks[i] + marks[j] != 6} if marks[i] else row)
                for i, row in enumerate(rows)]
    live, targets = prune(types, moves, rows)
    # One ordered starting frame suffices for each slot. The possible
    # terminal frames are retained modulo the terminal chart stabilizer.
    edges = {}
    for h, x in enumerate(types):
        if x not in live:
            continue
        i, j, k = triples[h]
        for g in x.group:
            if (x, g[i]) in edges:
                continue
            seq = [g[a] for a in x.sphere.cycles[i, j, k]]
            records = []
            for q in sorted(targets[h]):
                y = types[q]
                I, J, K = triples[q]
                f = [-1] * x.n
                for a, b in zip(seq, y.sphere.cycles[I, J, K]):
                    f[a] = b
                records.append((y, I, tuple(f)))
            assert records
            edges[x, g[i]] = records
    assert len(edges) == sum(x.n for x in live)
    return sorted(live, key=lambda x: x.name), edges


# Names agree with contacts.py. The hexadecimal digits list matched pairs.
JOINT = "12-01234568"
ATTACHED = "12-012457"
SEAM = "12-0145"
PATH = {"12-01234567": "L", "12-01234657": "T", "12-01235b8a": "U",
        ATTACHED: "K", SEAM: "V"}
FLAT = "12-012367"
LINE = {"12-0123456789", "12-0123456879"}
APEX = "12-0123465b798a"
HUBS = {"12-0123456789", "14-0123456789ab"}
SPECIAL = {APEX: "A", "14-012345689b": "B", "14-01245789": "B",
           "14-012345798a": "C", "14-01354689": "C"}


def sheet_types(x):
    if x.name in PATH:
        return PATH[x.name]
    if x.name == FLAT:
        return "F"
    if x.name == JOINT:
        return "J"
    if x.name in LINE:
        return "I"
    assert x.name == APEX
    return "A"


def ring(x):
    if x.name == FLAT:
        return (4, 5, 11, 9, 8, 10)
    if x.name == ATTACHED:
        return (3, 11, 9, 8)
    if x.name == SEAM:
        return (10, 2, 3, 11)
    if x.name == "12-01235b8a":
        return (4, 6, 7, 9)
    return (10, 8, 9, 11)


def opposite(x, i, j):
    return i != j and j not in x.sphere.N[i] and not x.sphere.N[i] & x.sphere.N[j]


def directions(x):
    # At an F vertex, R and G are the two ambient antipodal directions.
    # Each boundary vertex has just its boundary direction, named E.
    if x.name == FLAT:
        return {"R": {10, 11}, "G": {4, 9}}
    seq = ring(x)
    return {"E": {seq[0], seq[-1]}}


def parallel(x, i, y, I, f, a, b):
    """The direction labels a,b are parallel in an equilateral sheet.

    If neither is the direction of the traversed edge, compare the two
    opposite slant edges of one of its incident triangles.
    """
    S = directions(x)[a]
    T = directions(y)[b]
    if i in S or I in T:
        return i in S and I in T
    shared = x.sphere.N[i] & x.dodeca
    return all((j in S) != (f[j] in T) for j in shared)


def sheets(live, edges):
    # The sheets consist of triangles not incident to a contact tetrahedron.
    d = [x for x in live if x.n == 12]
    assert {x.name for x in d} == set(PATH) | {FLAT, APEX, JOINT} | LINE
    tally = defaultdict(int)
    for x in d:
        kind = sheet_types(x)
        if kind == "A":
            assert not x.dodeca
            continue
        if kind in "IJ":
            ends = {10, 11}
            assert opposite(x, *sorted(ends)) and ends <= x.dodeca
            assert all({g[10], g[11]} == ends for g in x.group)
            if kind == "J":
                assert x.dodeca == {7, 9, 10, 11}
                assert x.sphere.N[10].isdisjoint(x.dodeca)
                assert (7, 9, 11) in x.sphere.cycles
            else:
                assert x.dodeca == ends
            for i in x.dodeca:
                for y, I, _ in edges[x, i]:
                    if i in ends:
                        assert y.name in LINE | {JOINT} and I in ends
                    elif y.name == JOINT:
                        assert I not in ends
                    else:
                        assert y.name == ATTACHED and I in {6, 10}
            continue
        seq = ring(x)
        assert set(seq) <= x.dodeca
        adj = {pair(i, j) for i, j in combinations(x.dodeca, 2) if j in x.sphere.N[i]
               and not x.dodeca & x.sphere.N[i] & x.sphere.N[j]}
        expected = set(pair(i, j) for i, j in zip(seq, seq[1:]))
        if kind == "F":
            expected.add(pair(seq[0], seq[-1]))
        assert adj == expected
        if kind == "K":
            assert x.dodeca == {3, 6, 8, 9, 10, 11}
            assert (6, 8, 10) in x.sphere.cycles
            for i in {6, 10}:
                assert all((y.name == JOINT and I in {7, 9}) or
                           (y.name == ATTACHED and I in {6, 10})
                           for y, I, _ in edges[x, i])
        elif kind != "V":
            assert set(seq) == x.dodeca
        dirs = directions(x)
        assert all(opposite(x, *sorted(ends)) for ends in dirs.values())
        for g in x.group:
            for ends in dirs.values():
                assert {g[j] for j in ends} == ends
        for i in seq:
            for y, I, f in edges[x, i]:
                other = sheet_types(y)
                assert other in "FLTUKV" and I in ring(y)
                tally[kind, other] += 1
                if kind != "F" and i in dirs["E"]:
                    assert (kind == "T") == (other == "T")
                    assert other != "F" and I in directions(y)["E"]
                if kind == "F" and other == "F":
                    assert parallel(x, i, y, I, f, "R", "R")
                    if i in dirs["R"]:
                        assert parallel(x, i, y, I, f, "G", "G")
                if kind == "F" and other != "F":
                    assert parallel(x, i, y, I, f, "G" if other == "T" else "R", "E")
    print("Apex, line and sheet charts, including the three types with attachments, pass.")
    print("Sheet frame counts", dict(sorted(tally.items())))


def special(live, edges):
    """Prove the closed alternative containing an isolated dodecahedron."""
    role = {x: SPECIAL.get(x.name, "P") for x in live
            if x.name in SPECIAL or x.name in HUBS}
    assert len(role) == 7
    labels = {}
    for x, a in role.items():
        if a == "P":
            assert x.mark == tuple((j, j+1) for j in range(0, x.n-2, 2))
            continue
        row = []
        for i in range(x.n):
            (b,) = {role[y] for y, _, _ in edges[x, i]}
            row.append(b)
        labels[x] = tuple(row)
        if a == "A":
            assert set(row) == set("BC")
        else:
            assert "A" in row
    for x, a in role.items():
        if a != "P":
            continue
        poles = {x.n-2, x.n-1}
        assert all(y == x for i in poles for y, _, _ in edges[x, i])
        for i in range(x.n-2):
            for y, I, f in edges[x, i]:
                if y not in labels:
                    continue
                b = role[y]
                assert b in "BC"
                for j in x.sphere.N[i]:
                    assert labels[y][f[j]] == (
                        "P" if j in poles else b if (j-i) % 2 == 0 else
                        "B" if b == "C" else "C")
    print("Apex neighbourhoods force the A,B,C,P system with alternating hub rings.")
    return role, labels


def verify(live, edges):
    print("Surviving charts", len(live))
    assert len(live) == 64
    names = {"12-01234679", "12-01235768", "14-012368"}
    closed = [x for x in live if x.name in names]
    assert len(closed) == 3
    for x in closed:
        if x.n == 12:
            assert all(y in closed for i in range(12) for y, _, _ in edges[x, i])
        else:
            # A special dodecahedron at one slot forces all the dodecahedral
            # slots, by connectivity. Every barrel slot is next to one.
            seen = {min(x.dodeca)}
            for _ in x.dodeca:
                seen.update({b for a in seen for b in x.sphere.N[a] & x.dodeca})
            assert seen == x.dodeca
            assert all(n & seen for n in x.sphere.N)
    import finite
    finite.check(closed)
    live = [x for x in live if x not in closed or x.n == 14]
    import solid
    solid.check(live, edges)
    sheets([x for x in live if x.name == SEAM or x.name not in solid.SOLID], edges)
    return edges, *special(live, edges)


def check():
    catalog = list(charts())
    live, _ = survivors([x for x in catalog if manifold_case(x)], forbid_pair=True)
    assert len(live) == 50 and all(allowed(x) for x in live)
    print("Without boundary degrees 4 and 7 the manifold case reduces to the main test.")
    return verify(*survivors([x for x in catalog if allowed(x)], forbid_pair=True))


if __name__ == "__main__":
    check()
