"""Coverage of the graph subspaces and the two-qubit geometry used in the proof."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
import operator
import subprocess
import pauli as p
from pauli import check
from sieve import representatives


def geometry():
    vertices = range(1, 16)
    stars = [
        tuple(W)
        for W in combinations(vertices, 5)
        if all(p.anti(i, j) for i, j in combinations(W, 2))
    ]
    edge = {x: frozenset(i for i, T in enumerate(stars) if x in T) for x in vertices}
    check(
        len(stars) == 6 and set(edge.values()) == set(map(frozenset, combinations(range(6), 2))),
        "complete graph on six vertices",
    )
    check(
        all(bool(p.anti(i, j)) == bool(edge[i] & edge[j]) for i, j in combinations(vertices, 2)),
        "anticommutation equals edge intersection",
    )
    check(
        {W for W in combinations(vertices, 3) if len(set().union(*(edge[i] for i in W))) == 6}
        == set(p.LINES),
        "perfect matchings",
    )
    qubits = [tuple(V) for t in p.EVEN for V in p.axes(t)]
    check(
        len(set(qubits)) == 20
        and {tuple(sorted((i, j, i ^ j))) for i, j in combinations(vertices, 2) if p.anti(i, j)}
        == set(qubits),
        "all qubit factorizations",
    )
    for W, t in product(p.LINES, range(16)):
        value = 1 + sum((-1) ** (p.trans(i) ^ p.anti(t, i)) for i in W)
        check(value in (0, 4), "squared form on an extension")
    for P in combinations(range(16), 3):
        a, b, c = P
        if not p.anti(b ^ a, c ^ a):
            continue
        for t in (-1, *p.EVEN):
            if t >= 0 and any({b ^ a, c ^ a} <= set(T) for T in p.axes(t)):
                continue
            # A fourth column gives full rank independently of the spinor.
            tags = [p.determinants().get(tuple(sorted((*P, v)))) for v in range(16) if v not in P]
            check(
                any(x and x[0] == "product" and t not in x[1] for x in tags),
                "noncommuting three-column extension",
            )
    return stars


def verify_maps(lines):
    keys = representatives()
    target = [sorted(p.restrictions(key)) for key in keys]
    seen = Counter()
    expected = ((g, a, b) for g in p.ROOTS for a, b in combinations(range(1, 128), 2) if b < a ^ b)
    count = 0
    for key, line in zip(expected, lines, strict=True):
        g, a, b, i, *bits = map(int, line.split())
        check(key == (g, a, b) and 0 <= i < len(keys) and len(bits) == 5, "witness index")
        f = [
            reduce(operator.xor, (z for j, z in enumerate(bits) if x >> j & 1), 0)
            for x in range(32)
        ]
        check(sorted(f) == list(range(32)), "invertible binary map")
        cols = sorted(tuple(sorted(f[x] for x in col)) for col in p.restrictions(key))
        check(cols == target[i], "transported local spans")
        seen[i] += 1
        count += 1
    check(count == 8001 and len(seen) == 198, "plane cover")
    return count


def run(roots, cover):
    counts = [
        [int(x) for x in row.split()]
        for row in subprocess.check_output([roots], text=True).splitlines()
    ]
    check(counts == [[103864, 15960], [104020, 110880], [104096, 378720]], "labelled graphs")
    maps = subprocess.check_output([cover], text=True, input=(p.HERE / "spaces.txt").read_text())
    return [counts, verify_maps(maps.splitlines()), geometry()]
