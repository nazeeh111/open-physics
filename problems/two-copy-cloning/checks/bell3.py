"""Integer and rational checks for the mixed-branch comparison of degree three.

Run with Python 3.10 or later. No third-party packages are needed.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path

LOW = Q(57631533, 100000000)
HIGH = Q(57631548, 100000000)
MASK = (15, 12, 3)
CASES = ((0, 0), (1, 0), (1, 1))


def require(statement, reason):
    if not statement:
        raise ValueError(reason)


def alphabet(group):
    return tuple(16 * group + p for p in range(1, 16) if p & MASK[group] == p)


def grade(word):
    result = 0
    for a in word:
        result ^= a & 15
    return result


def multiply(left, right):
    out = list(left)
    for a in right:
        if out and out[-1] // 16 == a // 16:
            p = out.pop() ^ a
            if p:
                out.append(a // 16 * 16 + p)
        else:
            out.append(a)
    return tuple(out)


def reverse_slots(a):
    g, p = divmod(a, 16)
    return 16 * (0, 2, 1)[g] + 4 * (p % 4) + p // 4


def canonical(x, y, b, w):
    # Put the first boundary at 1, then name the axes by first occurrence.
    if x == 2:
        y, b = 3 - y, reverse_slots(b)
        w = tuple(map(reverse_slots, w))
    hi, lo = {0: 0}, {0: 0}

    def rename(a):
        g, p = divmod(a, 16)
        return 16 * g + 4 * hi.setdefault(p // 4, len(hi)) + lo.setdefault(p % 4, len(lo))

    return y, tuple(map(rename, w)), rename(b)


@lru_cache(None)
def index(x, y, b, w):
    if w and w[0] // 16 == x:
        b ^= w[0] & 15
        w = w[1:]
    if w and w[-1] // 16 == y:
        w = w[:-1]
    if not w and x == y:
        b &= 15 ^ MASK[x]
    return min(canonical(x, y, b, w), canonical(y, x, b ^ grade(w), w[::-1]))


def rows(group):
    result = []
    for x in (1, 2):
        suffixes = [()] + [(a,) for h in range(3) if h not in (x, group) for a in alphabet(h)]
        for w in suffixes:
            result.append((x, w))
            if w or x != group:
                result.extend((x, (a,) + w) for a in alphabet(group))
    return result


def block(group, b):
    r = rows(group)
    return [[index(x, y, b ^ grade(w), multiply(w[::-1], v))
             for y, v in r] for x, w in r]


def zero_forms(keys):
    forms = {}
    for y, w, _ in keys:
        if y == 1 and grade(w) & 3:
            count = Counter(index(1, 1, b, w) for b in range(16))
            forms[tuple(sorted(count.items()))] = count
    return forms


def energy(total, q):
    c = 1 / q
    k = c / (q - 1)
    d = 1 - c - k / 16
    require(q > Q(5, 4) and d > 0, "invalid threshold")
    a, p, b, h = total
    return c * a + (k + k * k / (16 * d)) * p + c * c / d * b + 2 * c * k / d * h


def functionals():
    t = Counter()
    a, p, b, h = (Counter() for _ in range(4))
    for x, y, j in product((1, 2), (1, 2), range(16)):
        i = index(x, y, j, ())
        if x == y:
            t[i] += 1
        a[i] += 1
        if j == 0:
            b[i] += 1
        for g in range(16):
            i = index(x, y, j, (g,) if g else ())
            p[i] += Q(1, 16)
            if j == 0:
                h[i] += Q(1, 16)
    return t, (a, p, b, h)


def pivots(matrix):
    """Each rounded trailing block is a lower bound on the exact Schur complement."""
    M = [row[:] for row in matrix]
    require(all(row == list(col) for row, col in zip(M, zip(*M))), "symmetry")
    ds = []
    for i, row in enumerate(M):
        p = row[i]
        require(p > 0, ("nonpositive pivot", i, p))
        ds.append(p)
        n = len(M)
        for j in range(i + 1, n):
            A, m = M[j], row[j]
            for l in range(j, n):
                A[l] -= (m * row[l]) // p
            A[j] -= n - 1 - i
    return min(ds)


def verify(path):
    data = json.loads(Path(path).read_text())
    require(set(data) == {"den", "square", "values", "weights", "factors"}, "input keys")
    D, L = data["den"], data["square"]
    require((D, L) == (10**17, 10**14), "scales")
    values = {(j, tuple(w), b): v for j, w, b, v in data["values"]}
    blocks = [block(g, b) for g, b in CASES]
    keys = {i for H in blocks for row in H for i in row}
    require(len(values) == len(data["values"]) == len(keys) == 1355 and keys == set(values), "keys")
    require(all(type(v) is int for v in values.values()), "integer values")
    forms = zero_forms(keys)
    require(len(forms) == 51, "annihilators")
    t, coords = functionals()

    def evaluate(form):
        return sum(a * values[j] for j, a in form.items()) / Q(D)

    require(evaluate(t) == 1, "normalization")
    require(all(evaluate(z) == 0 for z in forms.values()), "unfinished marginal")
    total = tuple(map(evaluate, coords))
    lower = energy(total, 4 * LOW)
    distance = energy(total, Q(23, 10)) - 1
    require(lower > 1 and distance > Q(1, 240), "lower or distance test")
    alpha, *terms = data["weights"]
    require(type(alpha) is int, "integer trace coefficient")
    left = Counter()
    for term, a in terms:
        Z = tuple(sorted(((x, tuple(w), b), v) for x, w, b, v in term))
        require(type(a) is int and Z in forms, "zero multiplier")
        for i, v in forms.pop(Z).items():
            left[i] += a * v
    require(not forms, "missing zero multiplier")
    for i, v in t.items():
        left[i] += alpha * v
    raw = Counter()
    minima = []
    require(len(data["factors"]) == len(blocks), "number of squares")
    for H, F, n, r in zip(blocks, data["factors"], (128, 137, 137), (48, 70, 95)):
        require(len(H) == len(F) == n and all(len(w) == r for w in F), "square dimensions")
        require(all(type(v) is int for w in F for v in w), "integer factors")
        minima.append(pivots([[values[i] for i in row] for row in H]))
        for j, f in enumerate(F):
            for l in range(j + 1):
                raw[H[j][l]] += (1 if j == l else 2) * sum(v*w for v, w in zip(f, F[l]))
    residual = sum(abs(energy([g[i] for g in coords], 4 * HIGH)
                       + Q(raw[i], L*L) - Q(left[i], D)) for i in keys)
    upper = Q(alpha, D) + residual / 8
    require(upper < 1, "upper comparison")
    print("coordinates", len(keys), "minimum pivots", *minima)
    print("moments", *total)
    print("lower excess", lower - 1, "distance", distance)
    print("trace weight", Q(alpha, D), "absolute residual", residual)
    print("upper margin", 1 - upper)
    print(LOW, "< degree-three threshold <", HIGH)
    return minima, total, lower, distance, residual, upper


if __name__ == "__main__":
    verify(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("bell3.json"))
