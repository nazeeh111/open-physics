"""Check the real inputs and deliberately damage copies in memory."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import json

import check
import check_five
import replay

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


failures_detected = []


def reject(name, function, *args):
    try:
        function(*args)
    except AssertionError:
        failures_detected.append(name)
    else:
        raise AssertionError("Accepted damaged input: " + name)


def independent_upper(V):
    """No supplied branch choices or deletion witnesses are used here."""
    def dot(u, v):
        return sum(a*b for a, b in zip(V[u], V[v]))
    pairs = 0
    allowed = (1 << len(V))-1
    forbid = [1 << i for i in range(len(V))]
    for i, j in combinations(range(len(V)), 2):
        assert dot(i, i)*dot(j, j) > dot(i, j)**2
        if not dot(i, j):
            pairs += 1
            forbid[i] |= 1 << j
            forbid[j] |= 1 << i
    bases = [sum(1 << v for v in triple) for triple in combinations(range(len(V)), 3)
             if all(not dot(i, j) for i, j in combinations(triple, 2))]
    assert len(V) == 31 and pairs == 71 and len(bases) == 17

    def solve(todo, candidates):
        if not todo:
            return 0
        choices = min((t & candidates for t in todo), key=int.bit_count)
        while choices:
            bit = choices & -choices
            w = solve([t for t in todo if not bit & t],
                      candidates & ~forbid[bit.bit_length()-1])
            if w is not None:
                return w | bit
            choices ^= bit
        return None

    assert solve(bases, allowed) is None
    for v in range(len(V)):
        left = [t for t in bases if not t & (1 << v)]
        selected = solve(left, allowed ^ (1 << v))
        assert selected is not None and not (selected >> v) & 1
        assert all((t & selected).bit_count() == 1 for t in left)
        assert all(dot(i, j) for i, j in combinations(range(len(V)), 2)
                   if selected & (1 << i) and selected & (1 << j))
    print("Independent exact cover found no marking and coloured all 31 deletions.")


def witness():
    original = json.loads(Path("cert/upper.json").read_text())
    independent_upper(original["rays"])
    check.upper(original, False)
    for tag, field, i, x in [
            ("zero vector", "rays", 5, [0, 0, 0]),
            ("antipodal duplicate", "rays", 7, [0, 0, -3]),
            ("rounded coordinate", "rays", 1, [0, 1.0, 0]),
            ("bogus basis", "tree", 0, 11),
            ("failed deletion", "deletions", 2, 0)]:
        broken = deepcopy(original)
        broken[field][i] = x
        reject(tag, check.upper, broken, False)
    broken = deepcopy(original)
    broken["tree"][1].pop()
    reject("missing branch", check.upper, broken, False)


def coverage():
    counts = replay.euler(replay.inventory(), 26)
    tasks = list(replay.plan(25))
    replay.check_plan(tasks, counts, 25)
    i = next(i for i, j in enumerate(tasks) if j.tag == "t12-08")
    reject("missing partition", replay.check_plan, tasks[:i]+tasks[i+1:], counts, 25)
    wrong = tasks[:]
    wrong[i] = wrong[i]._replace(part=9)
    reject("duplicated partition", replay.check_plan, wrong, counts, 25)
    wrong = tasks[:]
    wrong[i] = wrong[i]._replace(order=False)
    reject("mixed ordering", replay.check_plan, wrong, counts, 25)


def geometry():
    # Derive a graph using only edges named in a real proof. A successful
    # verification proves the obstruction even with this subset of edges.
    with Path("cert/library/all.jsonl").open() as f:
        index, mode, proof = json.loads(next(f))
    assert index == 1 and mode == "P"
    graph = [set() for _ in range(1+max(max(row[:4]) for row in proof))]
    for row in proof:
        for u, v in zip(row[:3], row[1:4]):
            graph[u].add(v)
            graph[v].add(u)
    check.geometry(graph, mode, proof)
    bad = deepcopy(proof)
    bad[0][-1] = 0
    reject("zero coefficient", check.geometry, graph, mode, bad)
    u, v = proof[0][:2]
    graph[u].remove(v)
    graph[v].remove(u)
    reject("missing path edge", check.geometry, graph, mode, proof)


def propagation():
    # Two clauses force a unit, which contradicts the final unit clause.
    formula = [[1, 2], [1, -2], [-1]]
    assert check_five.verify(2, formula, ["4 1 0 1 2 0", "5 0 4 3 0"]) == 2
    reject("missing conflict", check_five.verify, 2, formula, ["4 1 0 1 0", "5 0 4 3 0"])
    reject("no empty clause", check_five.verify, 2, formula, ["4 1 0 1 2 0"])
    reject("non-unit hint", check_five.verify, 2, formula, ["4 0 1 2 3 0"])
    V, E, T = check_five.graph()
    rows = Path("cert/mod5/covers.txt").read_text().splitlines()
    check_five.cnf(len(V), E, T, rows[:1])
    reject("adjacent marks", check_five.cnf, len(V), E, T, ["1"*len(V)])
    reject("uncovered hole", check_five.cnf, len(V), E, T, ["2"*len(V)])


if __name__ == "__main__":
    witness()
    coverage()
    geometry()
    propagation()
    print("Rejected", len(failures_detected), "damaged inputs.")
    print(", ".join(failures_detected))
