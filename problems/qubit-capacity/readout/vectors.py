"""Direct floating-point diagnostics on complex input vectors.

Run with python3 -I -B vectors.py. These checks use the dilation itself.
The rational certificates and the arbitrary-length argument are separate.
"""

from itertools import product
from math import cos, prod, sin, sqrt
from random import Random

P = (((1, 0), (0, 1)), ((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
PHASE = ((1, 1, 1, 1), (1, 1, 1j, -1j), (1, -1j, 1, 1j), (1, 1j, -1j, 1))
CUBIC = 0.675130870566646
PAIR = 0.6748071019796296
TARGET = 10127 / 15000


def action(g, bits):
    """For each basis input, return the unique output and matrix entry."""
    ans = []
    for col in bits:
        out = tuple(int(P[i][0][x] == 0) for i, x in zip(g, col))
        ans.append((bits.index(out), prod(P[i][y][x] for i, x, y in zip(g, col, out))))
    return ans


def weight(t, p, e, g, three):
    active = [i for i, x in enumerate(g) if x]
    idle = prod(p[e[i]] for i, j in enumerate(g) if not j)
    a = sum(e[i] == 0 for i in active)
    b = sum(e[i] == g[i] for i in active)
    c = len(active) - a - b
    if not active:
        return idle
    if len(active) == 1:
        if three:
            return idle * (2 * p[0] * p[1] / (t * (p[0] + p[1])) if not c else p[1] / t)
        r = 0.332168959763797
        return idle * t * (r if not c else 0.5 - r)
    if three:
        table = {(2, 0): 9481, (2, 1): 17555, (1, 0): 5192, (0, 0): 1098}
        if len(active) == 3:
            table = {
                (3, 0): 2573,
                (3, 1): 5659,
                (2, 0): 1781,
                (2, 1): 2138,
                (1, 0): 574,
                (0, 0): 12,
            }
        return idle * t ** len(active) * table[a + b, min(a, b)] / 100000
    table = {
        (2, 0): -0.0101668753502998,
        (2, 1): 0.277204357410736,
        (1, 0): 0.0325657388516802,
        (0, 0): 0.051349781266421,
    }
    return idle * t**2 * table[a + b, min(a, b)]


def norm2(x):
    return sum(abs(z) ** 2 for row in x for z in row)


def check_lift(n, three, reps):
    rng = Random(237 + n)
    t = CUBIC if three else PAIR
    p = [(1 + 3 * t) / 4] + [(1 - t) / 4] * 3
    bits = list(product(range(2), repeat=n))
    errors = list(product(range(4), repeat=n))
    indices = {e: i for i, e in enumerate(errors)}
    actions = {e: action(e, bits) for e in errors}
    amps = [sqrt(prod(p[k] for k in e)) for e in errors]
    labels = [g for g in errors if three or sum(map(bool, g)) <= 2]
    env = {}
    for g in labels:
        links = []
        for j, e in enumerate(errors):
            i = indices[tuple(x ^ y for x, y in zip(e, g))]
            z = prod(PHASE[x][y] for x, y in zip(e, g))
            val = z * weight(t, p, e, g, three) / (amps[j] * amps[i])
            links.append((i, val))
        assert all(
            abs(z - links[i][1].conjugate()) < 1e-12 and links[i][0] == j
            for j, (i, z) in enumerate(links)
        )
        env[g] = links
    worst = 0
    gaps = []
    for rep in range(reps):
        u = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in bits]
        scale = sqrt(sum(abs(z) ** 2 for z in u))
        u = [z / scale for z in u]
        terms = [(g, rng.gauss(0, 1) / sqrt(len(labels))) for g in labels]
        if rep == 0:
            terms = [(g, 1.0) for g in labels if sum(map(bool, g)) == 1]
        if rep == 1:
            terms = [
                (g, 1.0) for g in labels if g[0] == g[1] != 0 and sum(map(bool, g)) == 2
            ]
        st = [[0j] * len(bits) for _ in errors]
        for j, e in enumerate(errors):
            for c, (r, v) in enumerate(actions[e]):
                st[j][r] = amps[j] * v * u[c]
        assert abs(norm2(st) - 1) < 1e-12
        recv = [[0j] * len(bits) for _ in errors]
        comp = [[0j] * len(bits) for _ in errors]
        for g, m in terms:
            for j, src in enumerate(st):
                for c, (r, v) in enumerate(actions[g]):
                    recv[j][r] += m * v * src[c]
                i, z = env[g][j]
                for r, y in enumerate(st[i]):
                    comp[j][r] += m * z * y
        adj = [0j] * len(bits)
        for j, e in enumerate(errors):
            for c, (r, v) in enumerate(actions[e]):
                adj[c] += amps[j] * v.conjugate() * (recv[j][r] - comp[j][r])
        worst = max(worst, max(map(abs, adj)))
        gaps.append(norm2(recv) - norm2(comp))
    assert worst < 1e-11
    assert min(gaps) > -1e-11
    if three:
        assert max(gaps) > 1e-2
    else:
        assert max(gaps) < 1e-11
    print(
        f"{n} sites, {reps} inputs: max first-moment residual {worst:.3g}, "
        f"second-moment gap [{min(gaps):.3g}, {max(gaps):.3g}]"
    )


def rotate(vector, word, angle):
    """Apply exp(i angle P_word) by signed permutation."""
    out = [cos(angle) * v for v in vector]
    for i, (j, phase) in enumerate(word):
        out[j] += 1j * sin(angle) * phase * vector[i]
    return out


def check_fidelity():
    # Start with a qubit on the first wire and a fixed pure state on the
    # remaining two. Mix by Pauli rotations, apply each of 64 errors, then
    # undo the rotations and trace out the other wires.
    rng = Random(175)
    bits = list(product(range(2), repeat=3))
    words = list(product(range(4), repeat=3))
    gates = {e: action(e, bits) for e in words}
    branch_sets = []
    for angle in (0, 1e-4, 0.03, 0.2, 0.8):
        rotations = [
            (gates[g], angle * rng.uniform(-1, 1))
            for g in ((1, 2, 3), (3, 3, 2), (2, 0, 1), (1, 3, 1))
        ]
        encoded = []
        for logical in (0, 1):
            vector = [complex(int(j == 4 * logical)) for j in range(8)]
            for gate, theta in rotations:
                vector = rotate(vector, gate, theta)
            encoded.append(vector)
        branches = {}
        for error in words:
            out = []
            for vector in encoded:
                row = [0j] * 8
                for k, (j, phase) in enumerate(gates[error]):
                    row[j] = phase * vector[k]
                for gate, theta in reversed(rotations):
                    row = rotate(row, gate, -theta)
                out.append(row)
            # The reference is left untouched. Project onto a Bell pair.
            branches[error] = (
                sum(abs(out[0][j] + out[1][j + 4]) ** 2 for j in range(4)) / 4
            )
        branch_sets.append(branches)

    trials = 0
    losses = {}
    for s in (CUBIC, CUBIC - 3e-6, TARGET, CUBIC + 3e-6):
        p = [(1 + 3 * s) / 4] + [(1 - s) / 4] * 3
        law = {e: prod(p[i] for i in e) for e in words}
        assert abs(sum(law.values()) - 1) < 1e-12
        for i, branches in enumerate(branch_sets):
            fidelity = sum(law[e] * branches[e] for e in words)
            if i == 0:
                assert abs(fidelity - p[0]) < 1e-12
                if s == TARGET:
                    assert abs(fidelity - 15127 / 20000) < 1e-12
            else:
                assert fidelity < p[0] - 1e-12
            if s == CUBIC:
                losses[i] = p[0] - fidelity
            if 0 < losses[i] <= 1e-5:
                # The same physical code is used at both noise levels.
                transfer = (-4 * s / CUBIC + 121000 * abs(s - CUBIC)) * losses[i]
                assert 4 * (fidelity - p[0]) <= transfer + 1e-12
            trials += 1
    assert 1e-12 < losses[1] < 1e-5
    print(f"{trials} three-qubit fidelity tests with all 64 physical error branches")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit(
            "Run without Python optimization so all assertions are checked."
        )
    check_lift(3, True, 24)
    check_lift(4, False, 12)
    check_fidelity()
