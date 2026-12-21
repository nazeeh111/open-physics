"""Second verification of the product-input inequality for cloning arrays.

Use the 32 amplitudes as polynomial variables, Cramer's rule for the five
subspaces, an approximate inverse certified by integer arithmetic and
fraction-free elimination for the five matrices. The candidate inverse
may use binary floats. Only the rounded integers enter the tests.
"""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path

INDEX = tuple(range(4))
D = 10**52
B = 10**26
S = 40 * B * B
P = 10**16
DIGEST = "3a7137a332790d6d8211d212ade709593f7821c46e88bff75407eec0b52e94f7"


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


# Integers represent exact endpoints with a common denominator at each step.
def times(u, v):
    a, b = u
    c, d = v
    products = (a * c, a * d, b * c, b * d)
    return min(products), max(products)


def quotient(u, v):
    c, d = v
    check(c * d > 0, "singular contact submatrix")
    nums = [B * x // y for x in u for y in v]
    uppers = [-((-B * x) // y) for x in u for y in v]
    return min(nums), max(uppers)


def determinant(M):
    # Laplace expansion along the last row. The subdeterminants are
    # independent of where this minor sits in the containing matrix.
    @lru_cache(None)
    def rec(indices):
        if not indices:
            return 1, 1
        n = len(indices)
        s = t = 0
        for j, i in enumerate(indices):
            if M[n - 1][i] == (0, 0):
                continue
            a, b = times(M[n - 1][i], rec(indices[:j] + indices[j + 1 :]))
            if (n - 1 + j) % 2:
                a, b = -b, -a
            s += a
            t += b
        return s, t

    return rec(tuple(range(len(M))))


def bracket():
    """Use the expanded polynomial on the positive interval."""

    def poly(x):
        return (
            8 * x**6
            + 8 * x**5 * D
            - 12 * x**4 * D**2
            - 4 * x**3 * D**3
            + 4 * x**2 * D**4
            - D**6
        )

    t = D * 87 // 100
    end = D * 88 // 100
    check(poly(t) < 0 < poly(end), "initial root")
    while end - t > 1:
        h = (end + t) // 2
        if poly(h) > 0:
            end = h
        else:
            t = h
    check(poly(t) <= 0 < poly(end), "root check")
    l, r = t, end
    f = isqrt(D * D - r * r)
    h = isqrt(D * D - l * l) + 1
    d0 = (l - h, r - f)
    d1 = (l + f, r + h)
    check(d0[0] > 0 and d1[1] < 2 * D, "column amplitudes")
    # gamma=4a(2a^2-1)/(1+a), evaluated
    # using the identities in the theorem.
    s = (
        D**4 + 4 * l * (D + l) * (l * l + D * l - D * D),
        D**4 + 4 * r * (D + r) * (r * r + D * r - D * D),
    )
    gamma = quotient(
        (4 * l * (2 * l * l - D * D), 4 * r * (2 * r * r - D * D)),
        (D * D * (D + l), D * D * (D + r)),
    )
    return d0, d1, quotient(s, (D**4, D**4)), gamma


def channel(side, k, i):
    # z(side,label,setting)
    return 16 * side + 4 * k + i


def dimensions():
    base = [()]
    for side, k in product(range(2), INDEX):
        for i in INDEX:
            for j in range(i, 4):
                base.append((channel(side, k, i), channel(side, k, j)))

    def cell(p, l):
        return [(channel(0, 0, i), channel(p, l, j)) for i, j in product(INDEX, INDEX)]

    return [
        base,
        cell(1, 0),
        cell(0, 1),
        cell(1, 1),
        [(channel(0, 0, i),) for i in INDEX],
    ]


def frame(block, words, rows, first, second):
    """Apply the six partitions directly to the amplitude monomials."""
    a = []
    for subset in combinations(INDEX, 2):
        amplitudes = []
        for side, k, i in product(range(2), INDEX, INDEX):
            own = (k in subset) != bool(side)
            if not own:
                amplitudes.append((0, 0))
            elif i == k:
                amplitudes.append(first)
            elif (i in subset) != bool(side):
                amplitudes.append(second)
            else:
                amplitudes.append((D, D))
        current = []
        for word in words:
            if word:
                h = (1, 1)
                for j in word:
                    h = times(h, amplitudes[j])
            else:
                h = 2 * D * D, 2 * D * D
            current.append(h)
        if any(h != (0, 0) for h in current):
            a.append(current)
    n = len(words)
    check(len(rows) == len(set(rows)) == len(a), "contact row count")
    U = list(zip(*a, strict=True)) if a else [()] * n
    M = [U[i] for i in rows]
    determinant0 = determinant(M)
    check(determinant0[0] * determinant0[1] > 0, "contact determinant")
    result = []
    for i in range(n):
        if i in rows:
            continue
        row = {words[i]: (B, B)}
        for j, k in enumerate(rows):
            cand = M.copy()
            cand[j] = U[i]
            l, r = quotient(determinant(cand), determinant0)
            if l or r:
                row[words[k]] = (-r, -l)
        result.append(row)
    return result


ACTIONS = tuple(
    tuple(
        channel(side ^ sw, perm[k], perm[i])
        for side, k, i in product(range(2), INDEX, INDEX)
    )
    for sw, perm in product(range(2), permutations(INDEX))
)


@lru_cache(None)
def orbit(w):
    return min(tuple(sorted(p[i] for i in w)) for p in ACTIONS)


def add(poly, w, a, weight=1):
    key = orbit(tuple(sorted(w)))
    lo, hi = poly.get(key, (0, 0))
    u, v = a
    x, y = weight * u, weight * v
    poly[key] = lo + min(x, y), hi + max(x, y)


def sum_into(out, source, scale):
    for key, interval in source.items():
        add(out, key, interval, scale)


def square(p, i):
    z = channel(p, i, i)
    return z, z


def objective(s, g):
    # Multiply all polynomials by S. Replace row sums of squares by one.
    # The mixed term in canonical coordinates is 2-r-u+ru-2 sum r_i u_i.
    h = {}
    add(h, (), s, S // B)
    add(h, (), (S, S), -2)
    for p, i in product(range(2), INDEX):
        add(h, square(p, i), (S, S))
        for j, k in product(INDEX, INDEX):
            w = (channel(p, i, j), channel(p, i, k))
            add(h, w, g, -S // (8 * B))
            add(h, w + square(p ^ 1, i), g, S // (8 * B))
    for i, j in product(INDEX, INDEX):
        add(h, square(0, i) + square(1, j), (S, S), 1 if i == j else -1)
    return h


def norm_eq(word):
    h = {}
    add(h, word, (S, S), -1)
    for k in INDEX:
        add(h, word + (channel(0, k, 0),) * 2, (S, S))
    return h


def product_form(left, right, reflect, cap):
    h = {}
    scale = (2 if reflect else 1) * S // (B * B)
    for a, c in left.items():
        for b, d in right.items():
            x = times(c, d)
            if not cap:
                add(h, a + b, x, scale)
            else:
                add(h, a + b, x, 2 * scale // 5)
                for k in INDEX:
                    add(h, a + b + square(0, k), x, -scale)
    return h


def bareiss(j, body, scale, selected):
    """Reverse elimination of the unmodified weight, with a strict reserve."""
    n = (75, 16, 15, 14, 1)[j]
    a = [[0] * n for _ in range(n)]
    change = Counter()
    for t, h, k in selected:
        if t == j:
            change[h] += 1
            if k != h:
                change[k] += 1
    check(max(change.values(), default=0) <= 7, "row sum of the later perturbation")
    for i in range(n):
        for k in range(i + 1):
            u = body[i * (i + 1) // 2 + k]
            check(type(u) is int, "weight entry")
            a[i][k] = u
        a[i][i] -= 4 * scale // 100000
    last = 1
    for i in reversed(range(n)):
        q = a[i][i]
        check(q > 0, "minor sign")
        for k in range(i):
            for h in range(k + 1):
                z, w = divmod(q * a[k][h] - a[i][k] * a[i][h], last)
                check(w == 0, "fraction-free division")
                a[k][h] = z
        last = q
    return n


def precondition(a):
    """Guess a scaled left inverse. Its quality is verified separately."""
    n = len(a)
    t = [
        [x / (2 * S) for x in r] + [float(i == j) for j in range(n)]
        for i, r in enumerate(a)
    ]
    for i in range(n):
        k = max(range(i, n), key=lambda k: abs(t[k][i]))
        t[k], t[i] = t[i], t[k]
        row = [x / t[i][i] for x in t[i]]
        t[i] = row
        for j in range(n):
            if i != j:
                w = t[j][i]
                t[j] = [x - w * y for x, y in zip(t[j], row, strict=True)]
    return [[round(P * x) for x in row[n:]] for row in t]


def inverse_test(columns, b, scale):
    # The true system is A z = r with these intervals for A and r.
    # E = I - RA. If ||E||_infty < eps, z = sum E^j Rr.
    # Certify the correction using integer row sums only.
    keys = sorted(set(b).union(*(set(q) for q in columns)))
    check(len(keys) == 100 and keys[:2] == [(), (0, 0)], "canonical monomials")
    keys = keys[2:]
    mid = []
    width = []
    u = []
    v = []
    for k in keys:
        ranges = [q.get(k, (0, 0)) for q in columns]
        mid.append([a + b for a, b in ranges])
        width.append(sum(b - a for a, b in ranges))
        lo, hi = b.get(k, (0, 0))
        u.append(lo + hi)
        v.append(hi - lo)
    n = len(mid)
    check(len(columns) == n == 98, "square system")
    R = precondition(mid)
    transposed = list(zip(*mid, strict=True))
    unit = 2 * S * P
    emax = old = tail = 0

    def ip(x, y):
        return sum(a * b for a, b in zip(x, y, strict=True))

    for i, row in enumerate(R):
        size = sum(abs(ip(row, c) - unit * (i == j)) for j, c in enumerate(transposed))
        nn = list(map(abs, row))
        emax = max(emax, size + ip(nn, width))
        entry = abs(ip(row, u)) + ip(nn, v)
        old = max(old, entry)
        if i >= 23:
            tail = max(tail, entry)
    check(emax * 10**9 < unit, "inverse accuracy")
    check(old < 100 * unit * scale, "right side")
    check(tail * 10**7 < 5 * unit * scale, "weight corrections")
    check(
        Fraction(tail, unit * scale)
        + Fraction(emax, unit - emax) * Fraction(old, unit * scale)
        < Fraction(1, 10**6),
        "geometric tail",
    )
    print("Inverse defect below 10^-9 and weight changes below 10^-6.")
    print(
        "Maximum scaled defect",
        emax * 10**18 // unit,
        "scaled first correction",
        tail * 10**12 // (unit * scale),
    )


def main():
    raw = Path(__file__).with_name("array_rank.json").read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "data file")
    data = json.loads(raw)
    scale = data["scale"]
    check(scale == 10**10, "denominator")
    chosen = [tuple(v) for v in data["selected"]]
    check(len(chosen) == len(set(chosen)) == 75, "selection")
    first, second, s, g = bracket()
    words = dimensions()
    cols = [norm_eq(words[0][i]) for i in data["equations"]]
    rhs = {}
    sum_into(rhs, objective(s, g), scale)
    selected = {}
    for k, (w, matrix) in enumerate(zip(words, data["matrices"], strict=True)):
        m = bareiss(k, matrix["lower"], scale, chosen)
        L = frame(k, w, matrix["pivots"], first, second)
        check(len(L) == m, "basis size")
        for i in range(m):
            for j in range(i + 1):
                entry = matrix["lower"][i * (i + 1) // 2 + j]
                if entry == 0 and (k, i, j) not in chosen:
                    continue
                current = product_form(L[i], L[j], i != j, k == 4)
                sum_into(rhs, current, -entry)
                if (k, i, j) in chosen:
                    selected[k, i, j] = current
        print("Uncorrected weight", k, "strictly above 4 times 10^-5 I, order", m)
    cols.extend(selected[v] for v in chosen)
    inverse_test(cols, rhs, scale)
    print("Each corrected form dominates 10^-5 I.")


if __name__ == "__main__":
    main()
