"""Reconstruct graph-basis actions from seven-bit signed permutation matrices.

No import from the graph or polynomial generators is used in this file.
The Pauli Y is represented as i XZ. A double use of a Hermitian Pauli
therefore has the extra multiplier (-1)^(number of Y factors).
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def phase(b):
    return 1 if b.bit_count() % 2 == 0 else -1


def matrix_action(operator, v):
    # Real part of the signed permutation, ignoring i for each Y.
    p, q = operator
    return tuple(phase((u ^ p) & q) * v[u ^ p] for u in range(128))


def compose(P, Q):
    return tuple((P[j][0], a * P[j][1]) for j, a in Q)


@lru_cache(maxsize=1)
def physical(graph):
    pairs = tuple((1 << i) | (1 << j) for j in range(7) for i in range(j))
    mask = [h for i, h in enumerate(pairs) if graph & (1 << i)]
    state = tuple((-1) ** sum((u & h) == h for h in mask) for u in range(128))
    vectors = [tuple(phase(i & u) * a for u, a in enumerate(state)) for i in range(128)]
    lookup = {v: i for i, v in enumerate(vectors)}
    require(len(lookup) == 128, "graph columns")

    def recover(op):
        images = []
        for v in vectors:
            w = matrix_action(op, v)
            images.append((lookup[tuple(w[0] * x for x in w)], w[0]))
        return tuple(images)

    ops = {(0, 0): tuple((i, 1) for i in range(128))}
    singles = []
    for j in range(7):
        x = 1 << j
        for q in [(x, 0), (0, x), (x, x)]:
            ops[q] = recover(q)
            singles.append(q)
    two = defaultdict(list)
    for a, b in combinations(singles, 2):
        if (a[0] | a[1]) & (b[0] | b[1]):
            continue
        p, q = a[0] | b[0], a[1] | b[1]
        mat = compose(ops[a], ops[b])
        ops[p, q] = mat
        two[mat[0][0]].append((p | q, phase(p & q), mat))
    require(len(ops) == 211 and sum(map(len, two.values())) == 189, "operator count")
    return ops, recover((127, 127)), dict(two), pairs


class Direct:
    def __init__(self, key):
        g, *indices = key
        self.ops, self.J, self.by_shift, self.pairs = physical(g)
        self.offsets = [0]
        for a in indices:
            self.offsets += [t ^ a for t in self.offsets]
        self.reps = sorted({min(t ^ u for u in self.offsets) for t in range(128)})
        self.coord = {
            (f, u): r ^ t
            for f, r in enumerate(self.reps)
            for u, t in enumerate(self.offsets)
        }
        self.position = {l: cell for cell, l in self.coord.items()}
        require(len(self.position) == 128, "block coordinates")
        self.points = [0] + indices
        self.lookup = {}

    def rotation(self):
        for (p, q), m in self.ops.items():
            if (p | q).bit_count() != 1:
                continue
            if all(
                m[x] == (x, sgn * m[0][1])
                for x, sgn in zip(self.points, (1, 1, -1, -1))
            ):
                return True
        return False

    def spin_terms(self):
        terms = []
        for (p, q), m in self.ops.items():
            if (p | q).bit_count() != 1:
                continue
            a = compose(m, self.J)
            hit = {x for x in self.points if a[x][0] in self.points}
            if len(hit) == 2:
                x, y = hit
                require(
                    a[x][0] == y and a[y][0] == x and a[x][1] == a[y][1], "spin cross"
                )
                terms.append((x, y))
        return terms

    def check_block(self, labels):
        if not labels:
            return False
        for p in range(1, 128):
            if any(phase(i & p) < 0 for i in self.points):
                continue
            signs = {phase(self.reps[f] & p) for f in labels}
            if signs == {1}:
                return False
            if signs == {-1}:
                # Compute the graph check by multiplying its generators.
                q = 0
                for i in range(7):
                    if p >> i & 1:
                        q ^= self.ops[1 << i, 0][0][0]
                if (p | q).bit_count() == 3:
                    return False
        return True

    def identities(self, x, y, z):
        # Collect the three cyclic terms using signed basis permutations.
        # An overall phase and an overall sign do not affect a zero test.
        key = (x, y, z)
        if key in self.lookup:
            return self.lookup[key]
        W = dict.fromkeys(self.pairs, 0)
        target = self.J[0][0] ^ x ^ y ^ z
        for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
            jb, v = self.J[b]
            for support, phase2, E in self.by_shift.get(jb ^ c, ()):
                out, s = E[a]
                h, t = E[c]
                require(h == jb and out == target, "signed matrix product")
                W[support] += phase2 * s * t * v
        sums = [sum(u for pair, u in W.items() if pair & (1 << j)) for j in range(7)]
        result = []
        for pair, coef in W.items():
            res = 5 * coef - sum(u for j, u in enumerate(sums) if pair & (1 << j))
            if res:
                result.append((pair, res))
        self.lookup[key] = tuple(result)
        return self.lookup[key]
