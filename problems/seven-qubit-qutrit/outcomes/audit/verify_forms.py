"""An independent expansion of the finite proof from physical matrices.

The proposed charts, choice of independent columns, and integer certificates
come from the main calculation. All coefficient, determinant, and membership
checks below reconstruct their claims without using its polynomial routines.
"""

from collections import Counter, defaultdict
from itertools import combinations

from physical import Direct, require
from polynomial import (
    POWERS,
    code,
    convert,
    det,
    digits,
    multiply,
    nonvanishing,
    powers_of_binomial,
    push,
    reduce_row,
    scale,
)


def insert(row, i, p, s=1):
    x = row.setdefault(i, {})
    push(x, p, s)
    if not x:
        del row[i]


class Audit:
    def __init__(self):
        self.counts = Counter()

    def parameters(self, chart, side):
        self.counts["charts"] += 1
        self.graph = h = Direct(chart.key)
        require(
            h.reps == chart.reps and self.graph.offsets == list(chart.offsets),
            "label order",
        )
        self.P = [convert(x) for x in chart.p]
        self.T = [convert(x) for x in chart.t]
        require(self.P[0] == self.T[0] == {0: 1}, "normalization")
        require(
            all(len(y) == 1 and abs(next(iter(y.values()))) == 1 for y in self.T),
            "phase signs",
        )
        self.R = [multiply(p, t) for p, t in zip(self.P, self.T)]
        self.positive = list(self.P)
        for x, y in combinations(self.P, 2):
            v = x.copy()
            push(v, y)
            self.positive.append(v)
        self.prod = {}
        # Write r_i for the ratio of conjugate reference amplitudes.
        # Multiplication of physical entries gives products of r_i.
        # Reduce r_i^2=p_i t_i. The remaining odd powers have the
        # same parity in each output coordinate and factor out.
        for i in range(8):
            self.prod[i] = multiply(*(self.R[j + 1] for j in range(3) if (i >> j) & 1))
        self.inv = []
        for v in self.T:
            ((e, x),) = v.items()
            self.inv.append({-e: x})
        self.basis = [
            {i: convert(p) for i, p in chart.free[j].items()}
            for j in range(len(chart.labels))
        ]
        self.residual = {}
        for f in sorted(chart.active):
            self.verify_columns(chart, f)
        if side.kind:
            self.verify_restriction(chart, side)
        self.branch = side.kind

    def product(self, *indices):
        seen = 0
        repeat = 0
        for i in indices:
            repeat |= seen & i
            seen ^= i
        return self.prod[repeat]

    def verify_columns(self, c, f):
        h = self.graph
        indices = [k for k in range(8) if (c.active[f] >> k) & 1]
        cols = [j for j, g in enumerate(c.labels) if f == g]
        rows = []
        for op, E in sorted(h.ops.items()) + [(None, h.J)]:
            if h.position[E[0][0]][0] != f:
                continue
            row = [{} for _ in indices]
            for i, point in enumerate(h.points):
                label, s = E[point]
                block, u = h.position[label]
                require(block == f, "row leaves block")
                if u not in indices:
                    continue
                offset = h.position[point][1]
                value = self.product(offset, u)
                if op is None:
                    value = multiply(value, self.inv[i])
                row[indices.index(u)] = scale(value, s)
            rows.append(row)
        coords, primary = c.conditions[f]
        require(tuple(indices) == coords and len(primary) == len(rows), "cross shape")
        for a, b in zip(rows, primary):
            x = reduce_row({i: p for i, p in enumerate(a) if p})
            y = reduce_row({i: convert(p) for i, p in enumerate(b) if p})
            require(x == y, "cross equation from physical Pauli")
        self.counts["cross rows"] += len(rows)
        used = c.choices[f]
        require(
            len({s for s, t in used}) == len({t for s, t in used}) == len(used),
            "pivot set",
        )
        require(len(used) + len(cols) == len(indices), "parameter count")
        B = [[rows[s][j] for _, j in used] for s, _ in used]
        require(nonvanishing(det(B), self.positive), "singular submatrix not excluded")
        others = sorted(set(range(len(indices))) - {j for _, j in used})
        free = [[self.basis[k].get(indices[j], {}) for k in cols] for j in others]
        require(nonvanishing(det(free), self.positive), "spanning set unverified")
        self.counts["block decompositions"] += 1
        values = []
        for row in rows:
            projected = []
            for k in cols:
                a = {}
                for j, u in enumerate(indices):
                    if row[j] and u in self.basis[k]:
                        push(a, multiply(row[j], self.basis[k][u]))
                projected.append(a)
            values.append(projected)
        require(not any(any(values[s]) for s, _ in used), "failed kernel projection")
        self.residual[f] = values

    def verify_restriction(self, c, side):
        F, G, H = POWERS[3:]
        if side.kind == "probability":
            require(self.P == [{0: 1}, {1: 1}, {1: 1}, {0: 1}], "magnitude case")
            factor = {2 + F + G: 1, H: 1}
            require(len(self.graph.spin_terms()) >= 3, "spin lower bound")
        elif side.kind == "one phase":
            require(self.graph.rotation(), "rotation axis")
            factor = {G: 1, F + H: 1}
        else:
            require(side.kind == "two phases", "unknown branch")
            factor = {F + G: 1, H: 1}
        require(convert(side.factor) == factor, "factor")
        active = set(c.labels)
        # Table 1 starts after the elimination of the cross equations.
        counts = {
            "probability": (9, 9, []),
            "one phase": (5, 2, [3, 5, 11]),
            "two phases": (5, 2, [13, 14, 15]),
        }
        require(
            (len(active), len(side.evidence), side.remaining) == counts[side.kind],
            "block counts in Table 1",
        )
        for f, (indices, _) in side.evidence.items():
            rows = [a for a in self.residual[f] if any(a)]
            determinant = det([rows[j] for j in indices])
            require(powers_of_binomial(determinant, factor), "determinant factor")
            active.remove(f)
            self.counts["binomial determinants"] += 1
        require(
            sorted(active) == side.remaining and not self.graph.check_block(active),
            "required factor",
        )

    def specialize(self, w):
        if not self.branch:
            return w
        out = {}
        for i, t in w.items():
            a, b, c, f, g, h = digits(i)
            require(not (a or b or c), "unexpected magnitude")
            if self.branch == "one phase":
                j = (f - h) * POWERS[3]
            else:
                require(self.branch == "two phases", "closed spin case")
                j = (f + h) * POWERS[3] + (g + h) * POWERS[4]
            push(out, {j: t}, (-1) ** (h & 1))
        return out

    def matrix(self, c, edges, side, groups):
        direct = self.graph
        sums = defaultdict(dict)
        for f, rows in self.residual.items():
            indices = [k for k, g in enumerate(c.labels) if f == g]
            for s, row in enumerate(rows):
                for k in range(len(c.labels)):
                    for j, v in zip(indices, row):
                        edge = min(j, k), max(j, k)
                        if edge in edges and v:
                            insert(sums["cross", f, s, k], edge, v, 1 if j < k else -1)
        for j, k in sorted(edges):
            f, g = c.labels[j], c.labels[k]
            for u, A in self.basis[j].items():
                y = direct.coord[f, u]
                for v, B in self.basis[k].items():
                    z = direct.coord[g, v]
                    w = multiply(A, B)
                    if direct.J[y][0] == z:
                        insert(
                            sums["spin"],
                            (j, k),
                            multiply(w, self.product(u, v)),
                            direct.J[y][1],
                        )
                    for i, x in enumerate(direct.points):
                        if x == y or x == z:
                            continue
                        d = direct.position[x][1]
                        values = direct.identities(x, y, z)
                        self.counts["ordered contractions"] += 1
                        if not values:
                            continue
                        p = multiply(self.product(d, u, v), w, self.inv[i])
                        for pair, coefficient in values:
                            insert(
                                sums["tensor", x ^ y ^ z, pair], (j, k), p, coefficient
                            )
        observed = defaultdict(set)
        for row in sums.values():
            v = {e: self.specialize(a) for e, a in row.items()}
            v = {e: p for e, p in v.items() if p}
            if v:
                (h,) = {c.labels[a] ^ c.labels[b] for a, b in v}
                observed[h].add(reduce_row(v))
        require(observed == groups, ("cubic coefficient mismatch", c.key))
        self.counts["equations"] += sum(map(len, observed.values()))
        if c.key == (104096, 1, 110, 126) and (1, 6) in edges:
            self.example(c, sums)

    def example(self, c, sums):
        """Check the printed example directly from the physical contractions."""
        r, s = POWERS[:2]
        u = {r: 1, s: 1}
        v = {0: -1, r: 1, s: 1}
        w = {0: 1, 2 * r: -1, r + s: -2, 2 * s: -1}
        require(self.P == [{0: 1}, v, {r: 1}, {s: 1}], "example magnitudes")
        require(self.T == [{0: 1}, {0: -1}, {0: 1}, {0: -1}], "example phases")
        require(c.labels == [3, 9, 9, 11, 11, 12, 13], "example blocks")
        for i, j, label, expected in [
            (0, 2, 9, {(2, 6): u}),
            (2, 3, 103, {(2, 6): {0: 1}}),
            (3, 5, 102, {(1, 6): w, (2, 6): v}),
        ]:
            actual = sums["tensor", label, (1 << i) | (1 << j)]
            require(reduce_row(actual) == reduce_row(expected), "example equation")
        total = v.copy()
        push(total, {0: 1})
        push(total, u, -1)
        require(not total and nonvanishing(w, self.positive), "example cancellation")
        self.counts["worked examples"] += 1

    def proofs(self, chart, shift, rows, certificates):
        # Work column by column using the transposed coefficient matrix.
        columns = defaultdict(dict)
        for i, row in enumerate(rows):
            for edge, terms in row:
                for degree, n in terms:
                    columns[edge, code(degree)][i] = n
        for edge, (factor, combination) in certificates.items():
            expected = convert(factor)
            require(nonvanishing(expected, self.positive), "zero not excluded")
            got = {}
            for (col, degree), entries in columns.items():
                x = sum(b * combination.get(i, 0) for i, b in entries.items())
                if x:
                    require(edge == col, "uncancelled coefficient")
                    got[degree] = x
            require(got == expected, "witness factor")
            self.counts["witnesses"] += 1
