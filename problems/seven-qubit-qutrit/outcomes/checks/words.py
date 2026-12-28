"""Graph coordinates of the two companions and the four reference amplitudes."""

from functools import lru_cache
from itertools import combinations, product

from algebra import (
    ONE,
    add,
    check,
    determinant,
    dot,
    exact_quotient,
    mul,
    parametrize,
    phase_forms,
    probability_forms,
)

ORIGIN = (0, 1, 2, 4)
SITES = tuple(1 << i for i in range(7))
PAIRS = tuple(a | b for a, b in combinations(SITES, 2))


def sign(a):
    return -1 if a.bit_count() % 2 else 1


def parse(line):
    values = iter(map(int, line.split()))
    graph, a, b, c, mask = (next(values) for _ in range(5))

    def space():
        n = next(values)
        check(0 <= n <= 3, "dimension")
        return [tuple(next(values) for _ in range(4)) for _ in range(n)]

    equations = space(), space(), space()
    active = {f: next(values) for f in range(16) if mask >> f & 1}
    check(
        not list(values)
        and 0 < mask < 65536
        and all(0 < m < 256 for m in active.values()),
        "case",
    )
    return (graph, a, b, c), equations, active


@lru_cache(None)
def graph_data(g):
    edges = [
        (a, b) for b in range(7) for a in range(b) if (g >> (b * (b - 1) // 2 + a)) & 1
    ]
    image = []
    for p in range(128):
        y = 0
        for i, j in edges:
            y ^= ((p >> j) & 1) << i
            y ^= ((p >> i) & 1) << j
        image.append(y)
    errors = [(0, 0)]
    for site in (*SITES, *PAIRS):
        support = [i for i in SITES if site & i]
        for axes in product((1, 2, 3), repeat=len(support)):
            p = sum(i for i, j in zip(support, axes) if j & 1)
            q = sum(i for i, j in zip(support, axes) if j & 2)
            errors.append((p, q))
    check(len(set(errors)) == len(errors) == 211, "error list")
    return image, sorted(errors)


class Chart:
    def __init__(self, key, equations, active):
        self.key = key
        self.active = active
        self.image, self.errors = graph_data(key[0])
        self.spin = self.image[127] ^ 127
        a, b, c = key[1:]
        self.offsets = (0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ b ^ a)
        check(len(set(self.offsets)) == 8, "independent differences")
        self.reps = []
        self.where = {}
        for j in range(128):
            if j in self.where:
                continue
            for u, k in enumerate(self.offsets):
                self.where[j ^ k] = len(self.reps), u
            self.reps.append(j)
        check(len(self.where) == 128 and len(self.reps) == 16, "partition")
        self.checks = []
        for p in range(1, 128):
            if all(sign(p & q) == 1 for q in key[1:]):
                weight = (p | self.image[p]).bit_count()
                self.checks.append((p, weight))
        check(len(self.checks) == 15, "check subspace")
        self.actions = [[] for _ in self.reps]
        self.spin_shifts = []
        self.physical = [[] for _ in range(128)]
        for p, q in self.errors:
            shift = self.image[p] ^ q
            f, d = self.where[shift]
            self.actions[f].append((d, self.character(p)))
            w = (p | q).bit_count()
            if w == 1:
                h, l = self.where[shift ^ self.spin]
                if not h:
                    self.spin_shifts.append(l)
            if w == 2:
                self.physical[shift].append((p | q, p))
        A, P, T = equations
        self.p = probability_forms(P)
        self.t = phase_forms(T)
        self.squares = [mul(x, y) for x, y in zip(self.p, self.t)]
        self.scale = self.p[0][ONE]
        for row in A:
            value = {}
            for coef, poly in zip(row, self.squares):
                add(value, poly, coef)
            check(not value, "square relation left over")
        self.positive = self.p.copy()
        for i, j in combinations(range(4), 2):
            z = self.p[i].copy()
            add(z, self.p[j])
            self.positive.append(z)
        self.free, self.conditions, self.choices, self.labels = {}, {}, {}, []
        self.residual = {}
        for f in sorted(active):
            coords = tuple(i for i in range(8) if active[f] >> i & 1)
            rows = self.cross(f, coords)
            check(rows, "empty block test")
            B, pivots = parametrize(rows, self.positive)
            self.choices[f] = pivots
            self.conditions[f] = coords, rows
            self.residual[f] = [[dot(r, v) for v in B] for r in rows]
            for v in B:
                j = len(self.labels)
                self.labels.append(f)
                self.free[j] = {i: x for i, x in zip(coords, v) if x}

    def character(self, p):
        return sum(1 << i for i, q in enumerate(self.key[1:]) if sign(p & q) < 0)

    def admissible(self, labels):
        occupied = set(labels)
        if len(occupied) < 4:
            return False
        for p, weight in self.checks:
            values = {sign(p & self.reps[f]) for f in occupied}
            if values == {1} or (weight == 3 and values == {-1}):
                return False
        return True

    def cross(self, f, coords):
        rows = []
        for d, k in self.actions[f]:
            row = [{} for _ in coords]
            for i, b in enumerate(ORIGIN):
                v = d ^ b
                if v in coords:
                    factor = self.p[0] if d & b else self.squares[i]
                    add(row[coords.index(v)], factor, sign(k & b))
            rows.append(row)
        # The pure case also gives orthogonality to the spin reversal of x.
        h, d = self.where[self.spin]
        if h == f:
            row = [{} for _ in coords]
            k = self.character(127)
            common = tuple(max(w[j] for p in self.t for w in p) for j in range(6))
            for i, b in enumerate(ORIGIN):
                v = d ^ b
                if v not in coords:
                    continue
                e, s = next(iter(self.t[i].items()))
                if d & b:
                    exponent = tuple(a - q for a, q in zip(common, e))
                    add(row[coords.index(v)], self.p[0], s * sign(k & b), exponent)
                else:
                    add(row[coords.index(v)], self.p[i], sign(k & b), common)
            rows.append(row)
        return rows

    def pairs(self):
        return set(combinations(range(len(self.labels)), 2))

    def prune(self, pairs):
        """An occupied row is independent of at least one endpoint of a nonzero minor."""
        while pairs:
            adjacent = [set() for _ in self.labels]
            for a, b in pairs:
                adjacent[a].add(self.labels[b])
                adjacent[b].add(self.labels[a])
            new = {
                (a, b) for a, b in pairs if self.admissible(adjacent[a] | adjacent[b])
            }
            if new == pairs:
                break
            pairs = new
        return pairs


# Three reductions by the same elementary determinant argument. A rejected
# block is forced to zero if the displayed binomial is nonzero.
SPECIAL = {
    (1187, 56, 70, 127): "probability",
    (1187, 56, 90, 99): "one phase",
    (33955, 42, 84, 127): "two phases",
}


def pivot_power(rows, factor):
    """Find a square submatrix with determinant a unit times a power of factor."""
    rows = [x for x in rows if any(x)]
    if not rows:
        return None
    n = len(rows[0])
    for indices in combinations(range(len(rows)), n):
        value = determinant([rows[i] for i in indices])
        if not value:
            continue
        for k in range(1, n + 1):
            value = exact_quotient(value, factor)
            if not value:
                break
            if len(value) == 1:
                return indices, k
    return None
