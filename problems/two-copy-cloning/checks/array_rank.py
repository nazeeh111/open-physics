"""Integer interval certificate for the rank-one four-setting comparison.

Run python3 -IBu array_rank.py in the directory containing array_rank.json.
No numerical optimizer or third-party module is used.
"""

import json
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt
from pathlib import Path

GRID = 10**80
G = range(4)
PAIRS = tuple(combinations(G, 2))
DIGEST = "3a7137a332790d6d8211d212ade709593f7821c46e88bff75407eec0b52e94f7"


def require(test, label):
    if not test:
        raise ArithmeticError(label)


class Box:
    """Closed interval [lo/GRID, hi/GRID] with directed rounding."""

    __slots__ = ("hi", "lo")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        if type(other) is int:
            return Box(self.lo + GRID * other, self.hi + GRID * other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is int:
            return self + (-other)
        return Box(self.lo - other.hi, self.hi - other.lo)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is int:
            if other >= 0:
                return Box(self.lo * other, self.hi * other)
            return Box(self.hi * other, self.lo * other)
        a, b, c, d = self.lo, self.hi, other.lo, other.hi
        v = (a * c, a * d, b * c, b * d)
        return Box(min(v) // GRID, -((-max(v)) // GRID))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.lo * self.hi > 0, "interval division by possible zero")
        return Box(GRID**2 // self.hi, -((-(GRID**2)) // self.lo))

    def sqrt(self):
        require(self.lo >= 0, "nonnegative radicand")
        return Box(isqrt(self.lo * GRID), isqrt(self.hi * GRID) + 1)

    def nonzero(self):
        return self.lo != 0 or self.hi != 0


def rational(a, b=1):
    require(type(a) is type(b) is int and b > 0, "fraction")
    return Box(a * GRID // b, -((-a * GRID) // b))


ZERO, ONE = rational(0), rational(1)


def parameters():
    # The defining polynomial is strictly increasing on this interval.
    def f(t):
        return (
            4 * t * t * (2 * t * t - GRID**2) * (t * t + GRID * t - GRID**2) - GRID**6
        )

    l, u = 87 * GRID // 100, 88 * GRID // 100
    require(f(l) < 0 < f(u), "initial bracket")
    while l + 1 < u:
        t = (l + u) // 2
        if f(t) < 0:
            l = t
        else:
            u = t
    require(f(l) < 0 <= f(u), "final bracket")
    a = Box(l, u)
    e = (1 - a * a).sqrt()
    s = 1 + 4 * a * (1 + a) * (a * a + a - 1)
    gamma = 4 * (s - 1).reciprocal()
    score = (4 + s) * rational(1, 16)
    require(
        (score - rational(57038075288506, 10**14)).lo > 0
        and (rational(57038075288507, 10**14) - score).lo > 0,
        "reported score",
    )
    require(
        (s - rational(5126, 1000)).lo > 0 and (rational(97, 100) - gamma).lo > 0,
        "cutoff constants",
    )
    return a, e, s, gamma


def solve(A, B):
    """Interval row elimination with row pivoting, followed by back substitution."""
    n, m = len(A), len(B[0])
    require(
        n == len(B) and all(len(r) == n for r in A) and all(len(r) == m for r in B),
        "square solve",
    )
    h = [list(x) + list(y) for x, y in zip(A, B, strict=True)]
    pivots = []
    for j in range(n):
        i = max(range(j, n), key=lambda i: abs(h[i][j].lo + h[i][j].hi))
        h[i], h[j] = h[j], h[i]
        t = h[j][j]
        inv = t.reciprocal()
        pivots.append(min(abs(t.lo), abs(t.hi)))
        for z in range(j + 1, n + m):
            h[j][z] *= inv
        for i in range(j + 1, n):
            k = h[i][j]
            if k.nonzero():
                for z in range(j + 1, n + m):
                    h[i][z] -= k * h[j][z]
    for j in range(n - 1, -1, -1):
        for i in range(j):
            for z in range(n, n + m):
                h[i][z] -= h[i][j] * h[j][z]
    return [row[n:] for row in h], min(pivots)


def positive(A):
    """Check the actual matrix dominates 10^(-5) I by Schur complements."""
    n = len(A)
    a = [r[:] for r in A]
    low = None
    for i in range(n):
        a[i][i] -= rational(1, 100000)
    for i in range(n):
        pivot = a[i][i]
        require(pivot.lo > 0, "positive pivot")
        low = pivot.lo if low is None else min(low, pivot.lo)
        inv = pivot.reciprocal()
        for j in range(i + 1, n):
            y = a[j][i] * inv
            for k in range(i + 1, j + 1):
                a[j][k] -= y * a[k][i]
    return low


ROWS = [None] + [
    (p, k, i, j)
    for p, k in product(range(2), G)
    for i, j in combinations_with_replacement(G, 2)
]
POSITION = {key: i for i, key in enumerate(ROWS)}


def entry(side, k, i, j):
    return POSITION[side, k, min(i, j), max(i, j)]


def classes():
    """Assign numbers by first appearance in the upper triangle."""
    n = len(ROWS)
    M = [[None] * n for _ in range(n)]
    count = 0
    actions = []
    for sw, r in product(range(2), permutations(G)):
        actions.append(
            [0] + [entry(p ^ sw, r[k], r[i], r[j]) for p, k, i, j in ROWS[1:]]
        )
    for i, j in combinations_with_replacement(range(n), 2):
        if M[i][j] is not None:
            continue
        pairs = {(i, j)}
        if i and ROWS[i][:2] == ROWS[j][:2]:
            p, k = ROWS[i][:2]
            pairs = {
                (entry(p, k, a, b), entry(p, k, c, d))
                for a, b, c, d in permutations(ROWS[i][2:] + ROWS[j][2:])
            }
        for x, y in pairs:
            for g in actions:
                h, l = g[x], g[y]
                require(M[h][l] in (None, count), "orbit collision")
                M[h][l] = M[l][h] = count
        count += 1
    require(
        n == 81 and count == 100 and M[0][0] == 0 and M[0][entry(0, 0, 0, 0)] == 1,
        "orbits",
    )
    return M


def objective(M, s, gamma):
    f = [ZERO] * 100
    f[0] = s

    def sign(i, j):
        return 1 - 2 * int(i == j)

    for i, j, k, l in product(G, repeat=4):
        q = M[entry(0, k, i, i)][entry(1, l, j, j)]
        f[q] -= rational(sign(i, j) * sign(i, k) * sign(j, l), 4)
        if k != l:
            f[M[entry(0, k, i, j)][entry(1, l, k, k)]] -= gamma * rational(1, 8)
            f[M[entry(0, k, l, l)][entry(1, l, i, j)]] -= gamma * rational(1, 8)
    return f


def equation(M, index):
    f = [ZERO] * 100
    f[M[index][0]] -= 1
    for k in G:
        f[M[index][entry(0, k, 0, 0)]] += 1
    return f


def atom(M, block, i, j):
    """One matrix entry as a list of (orbit number, coefficient)."""
    if block == 0:
        return [(M[i][j], ONE)]
    if block == 4:
        h = entry(0, 0, i, j)
        return [(M[0][h], rational(2, 5))] + [
            (M[entry(0, k, k, k)][h], -ONE) for k in G
        ]
    side, l = {1: (1, 0), 2: (0, 1), 3: (1, 1)}[block]
    return [(M[entry(0, 0, i // 4, j // 4)][entry(side, l, i % 4, j % 4)], ONE)]


def contact(a, e, block, subset):
    """Use sqrt(2) times the amplitudes. Only the 81-row block needs the scale."""

    def x(p, k, i):
        if (k in subset) == bool(p):
            return ZERO
        if i == k:
            return a - e
        return a + e if (i in subset) == (k in subset) else ONE

    if block == 0:
        return [ONE] + [
            x(p, k, i) * x(p, k, j) * rational(1, 2) for p, k, i, j in ROWS[1:]
        ]
    if block == 4:
        return [x(0, 0, i) for i in G]
    side, l = {1: (1, 0), 2: (0, 1), 3: (1, 1)}[block]
    return [x(0, 0, i) * x(side, l, j) for i, j in product(G, G)]


def basis(a, e, block, pivots):
    n = (81, 16, 16, 16, 4)[block]
    U = [contact(a, e, block, p) for p in PAIRS]
    U = [v for v in U if any(y.nonzero() for y in v)]
    r = len(pivots)
    require(
        len(U) == r == (6, 0, 1, 2, 3)[block] and len(set(pivots)) == r, "contact rank"
    )
    require(all(type(i) is int and 0 <= i < n for i in pivots), "contact positions")
    keep = [i for i in range(n) if i not in pivots]
    if not r:
        return [[(i, ONE)] for i in keep]
    C, low = solve(
        [[v[i] for i in pivots] for v in U], [[v[i] for i in keep] for v in U]
    )
    require(low * 100 > GRID, "contact pivot margin")
    return [
        [(i, ONE)] + [(pivots[j], -C[j][l]) for j in range(r)]
        for l, i in enumerate(keep)
    ]


def contribution(M, block, left, right, double):
    col = {}
    for i, y in left:
        for j, z in right:
            h = y * z
            if double:
                h = h * 2
            for label, w in atom(M, block, i, j):
                col[label] = col.get(label, ZERO) + h * w
    return {k: x for k, x in col.items() if x.nonzero()}


def verify(data):
    require(
        data["scale"] == 10**10 and len(data["matrices"]) == 5, "certificate format"
    )
    a, e, s, gamma = parameters()
    M = classes()
    target = objective(M, s, gamma)
    indices = data["equations"]
    require(
        len(indices) == 23 and all(type(i) is int and 0 <= i < 81 for i in indices),
        "equations",
    )
    columns = [equation(M, i) for i in indices]
    chosen = [tuple(x) for x in data["selected"]]
    require(len(chosen) == len(set(chosen)) == 75, "number of repairs")
    corrections = {}
    weights = []
    for block, record in enumerate(data["matrices"]):
        U = basis(a, e, block, record["pivots"])
        n = len(U)
        factor = [[ZERO] * n for _ in range(n)]
        lower = record["lower"]
        require(len(lower) == n * (n + 1) // 2, "weight count")
        for i, row in enumerate(U):
            for j in range(i + 1):
                pos = (block, i, j)
                t = rational(lower[i * (i + 1) // 2 + j], data["scale"])
                factor[i][j] = factor[j][i] = t
                if not t.nonzero() and pos not in chosen:
                    continue
                col = contribution(M, block, row, U[j], i != j)
                for k, w in col.items():
                    target[k] -= t * w
                if pos in chosen:
                    corrections[pos] = [col.get(k, ZERO) for k in range(100)]
        weights.append(factor)
    require(set(chosen) == set(corrections), "repair indices")
    columns.extend(corrections[p] for p in chosen)
    # The omitted entries correspond to the constant and X_0(0,0).
    # The two contact equations in the paper recover these coordinates.
    matrix = [list(x) for x in zip(*columns, strict=True)][2:]
    answer, low = solve(matrix, [[v] for v in target[2:]])
    require(2 * low > GRID, "pivot margin in the 98 by 98 system")
    print(
        "Linear system pivots",
        len(answer),
        "minimum scaled by 10^12",
        low * 10**12 // GRID,
    )
    for (block, i, j), (t,) in zip(chosen, answer[23:], strict=True):
        require(max(abs(t.lo), abs(t.hi)) * 10**6 < GRID, "size of repair")
        H = weights[block]
        H[i][j] = H[j][i] = H[i][j] + t
    for j, H in enumerate(weights):
        low = positive(H)
        print(
            "Block", j, "order", len(H), "minimum scaled by 10^12", low * 10**12 // GRID
        )
    print("All five repaired matrices dominate 10^(-5) I.")


if __name__ == "__main__":
    blob = Path(__file__).with_name("array_rank.json").read_bytes()
    require(sha256(blob).hexdigest() == DIGEST, "data digest")
    verify(json.loads(blob))
