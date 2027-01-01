"""Track local inspection radii and recheck the mixed-system walk certificate.

The imported project modules are the executable companions to proofs/assembly.md.
Run this file in a fresh assertion-enabled Python process.
"""
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("This verifier requires assertion-enabled Python")

PROOFS = Path(__file__).resolve().parents[2] / "proofs"
sys.path.insert(0, str(PROOFS))
import assembly as a
import links as l


def local_rounds():
    candidate = {(n, i): l.shell(n, i) for n, g in l.links.items() for i in g.rep}
    assert len(candidate) == 30
    first = set()
    for key, row in candidate.items():
        n, _ = key
        if next(l.solutions(n, row.copy()), None):
            first.add(key)
    assert len(first) == 8 and first == set(l.solve())
    print("Under local isolation, the first shell test reduces 30 marked types to eight")


def check():
    local_rounds()
    charts = a.classify()
    transitions, degrees, states = a.flags({z: charts[z] for z in "ABCP"})
    assert len(states) == 188
    # Recover exactly the original candidate count for crossing a flag.
    raw = 0
    for x, i, j, k in states:
        G, m, t = charts[x]
        y = t[i]
        H, n, u = charts[y]
        ring = G.cyc(i, j, k)
        sig = tuple(zip((t[v] for v in ring), G.sig(m, i, ring)))
        for z, p, q, r in states:
            if z == y and u[p] == x:
                cyc = H.cyc(p, q, r)
                rev = tuple(zip((u[v] for v in cyc), H.sig(n, p, cyc, True)))
                raw += int(sig == rev)
    assert raw == len(states) + 4
    a.nil_check(transitions, degrees, "mixed")
    payload = json.loads((PROOFS / "walks.json").read_text())["mixed"]
    labels = [[a.read_label(g) for g in row] for row in payload]
    assert states[0][0] == "A"
    assert 120 == 6 * sum(s[0] == "A" for s in states)
    # Only move zero changes the central vertex. Labels equal to the
    # identity allow a return path carrying no extra group element.
    dist = [0] + [1000] * (len(states) - 1)
    for _ in states:
        old = dist.copy()
        for i, step in enumerate(transitions):
            for j, q in enumerate(step):
                if labels[i][j] == a.I:
                    dist[q] = min(dist[q], dist[i] + int(j == 0))
        if old == dist:
            break
    assert max(dist) == 2
    costs = {}
    for i, step in enumerate(transitions):
        for j, q in enumerate(step):
            z = labels[i][j]
            costs[z] = min(costs.get(z, 1000), dist[i] + int(j == 0) + dist[q])
    # Products of up to three of these closed walks suffice.
    ball = {a.I: 0}
    for _ in range(3):
        for g, u in list(ball.items()):
            for h, v in costs.items():
                z = a.mult(g, h)
                ball[z] = min(ball.get(z, 1000), u + v)
    vectors = {g[1] for g in ball if g[0] == a.I[0] and ball[g] <= 6}
    assert {(-2, 1), (-1, -1)} <= vectors
    print("State alignment costs at most 2 changes of center.")
    print("Independent translations cost at most 6 changes each.")
    print("At most six flags of the base state share a center.")


if __name__ == "__main__":
    check()
