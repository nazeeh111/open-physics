"""Independent polynomial replay with unbounded integers, without calling C++."""

from array import array
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, prod
from operator import mul
import columns
import sphere8

N = 8
R = 10**11
D = 10**14
B = 37
SIGNS = list(product((1, -1), repeat=7))


def spans(a):
    # Delete the first coordinate. It is determined by the other seven
    # because a[0] is nonzero. Insert incident signs by integer elimination.
    pivots = {}
    for signs in SIGNS:
        if a[0] + sum(map(mul, a[1:], signs)):
            continue
        row = signs
        for j in range(7):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            ref = pivots[j]
            row = tuple(ref[j] * v - row[j] * w for v, w in zip(row, ref))
        if len(pivots) == 7:
            return True
    return False


def rows():
    found = []
    for seq in combinations_with_replacement(range(15), 8):
        s = sum(seq)
        if s % 2 or 2 * seq[-1] > s or gcd(*seq) != 1:
            continue
        # In base 512 every subset sum has at most 256 representations.
        digits = prod(1 + (1 << (9 * j)) for j in seq)
        if (digits >> (9 * (s // 2))) % 512 < 14:
            continue
        a = seq[::-1]
        if spans(a):
            assert a[0] <= 9
            found.append(a)
    return found


# Code 0 is the constant. Other codes are edges in K_9, also for
# the positivity check which uses only its first eight vertices.
EDGES = [(0, 0)] + list(combinations(range(9), 2))
INDEX = {edge: k for k, edge in enumerate(EDGES)}


def edge(i, j):
    return INDEX[(min(i, j), max(i, j))] if i != j else 0


def expansion(law):
    raw = list(combinations(range(8), 2))
    entries = {}
    for pattern, weight in law["orbits"]:
        if not (0 < len(pattern) <= 3):
            raise ValueError(pattern)
        used = sorted(set(i for p in pattern for i in raw[p]))
        orbit = set()
        for a in permutations(range(8), len(used)):
            f = dict(zip(used, a))
            code = tuple(sorted(edge(f[raw[p][0]], f[raw[p][1]]) for p in pattern))
            orbit.add(code)
        for code in orbit:
            odd = set()
            for k in code:
                odd.symmetric_difference_update(EDGES[k])
            assert code not in entries and odd
            entries[code] = (tuple(sorted(odd)), weight)
    return entries


def partition(a):
    if a is None:
        return (1,) * 8
    # Only the equality pattern and zero support matter to the action.
    return tuple(a.index(x) + 1 if x else 0 for x in a)


def encode(row):
    v = 0
    for e in row:
        v = B * v + e
    return v


@lru_cache(maxsize=5)
def classes(pattern, degree):
    # Build the orbit of each unordered product under consecutive swaps of
    # equal weights. Index all orderings to make the contraction inexpensive.
    maps = []
    for i in range(7):
        if pattern[i] != pattern[i + 1]:
            continue
        f = list(range(9))
        f[i], f[i + 1] = i + 1, i
        maps.append([edge(f[u], f[v]) for u, v in EDGES])
    zeros = {i for i, x in enumerate(pattern) if not x}
    table = array("i", [-1]) * (B**degree)
    count = 0
    for seed in combinations_with_replacement(range(B), degree):
        if table[encode(seed)] != -1:
            continue
        vanish = any(sum(u in EDGES[j] for j in seed if j) % 2 for u in zeros)
        if not vanish:
            count += 1
        number = 0 if vanish else count
        stack = [seed]
        while stack:
            r = stack.pop()
            if table[encode(r)] != -1:
                continue
            for p in permutations(r):
                table[encode(p)] = number
            for f in maps:
                v = tuple(sorted(f[j] for j in r))
                if table[encode(v)] == -1:
                    stack.append(v)
    assert table[0] == 1
    return table, count


@lru_cache(None)
def characters(odd):
    return tuple(prod(s[j - 1] for j in odd if j) for s in SIGNS)


def left(a, h, coeff, table, size):
    out = [0] * (size + 1)
    if a is None:
        out[1] = D
        muls = {odd: 1 for odd, _ in coeff.values()}
        den = D
    else:
        F = [abs(a[0] + sum(map(mul, a[1:], s))) for s in SIGNS]
        out[1] = D * sum(F)
        den = D * 128 * sum(a)
        muls = {
            odd: sum(map(mul, F, characters(odd)))
            for odd in set(odd for odd, _ in coeff.values())
        }
        for j, c in enumerate(a):
            e = edge(j, 8)
            for degree, v in enumerate(h):
                out[table[encode((e,) * degree)]] -= 128 * c * v
    for code, (odd, z) in coeff.items():
        out[table[encode(code)]] += muls[odd] * z
    assert out[0] == 0
    return den, out


def right_small(rows, table, ans):
    # The 333 columns consist of a vertex and an edge or constant.
    # Contract pairs of columns of the coefficient matrix as integer vectors.
    assert all(len(r) == 333 for r in rows)
    cols = list(zip(*rows, strict=True))
    for i, x in enumerate(cols):
        u, c = divmod(i, B)
        for j, y in enumerate(cols[: i + 1]):
            v, b = divmod(j, B)
            pos = table[(edge(u, v) * B + c) * B + b]
            ans[pos] += sum(map(mul, x, y)) * (1 if i == j else 2)


def right_large(block, n, table, ans):
    # For the two fourth degree tests collect products in pairs of factors.
    # A pair is a scalar edge (or constant) and, when present, a tensor index.
    k, d, rows = block
    e = [0] + [edge(i, j) for i, j in combinations(range(n), 2)]
    labels = []
    if (k, d) == (0, 2):
        labels = [(0, 0, i, j) for i, j in combinations_with_replacement(e, 2)]
    elif (k, d) == (1, 1):
        labels = [(i, 0, a, 0) for i in range(n) for a in e]
    elif (k, d) == (2, 1):
        labels = [(i, j, a, 0) for i in range(n) for j in range(n) for a in e]
    else:
        raise ValueError((k, d))
    twos = [[B**3 * edge(i, j) for j in range(n)] for i in range(n)]
    ones = [[B**2 * edge(i, j) for j in range(n)] for i in range(n)]
    for row in rows:
        assert len(labels) == len(row)
        # For k=0 the two monomials have two scalar factors each.
        active = []
        if k == 0:
            for (_, _, i, j), x in zip(labels, row):
                if not x:
                    continue
                c = i * B + j
                base = c * B * B
                ans[table[base + c]] += x * x
                for v, y in active:
                    ans[table[base + v]] += 2 * x * y
                active.append((c, x))
        else:
            for (u, v, c, _), x in zip(labels, row):
                if not x:
                    continue
                t = twos[u]
                q = ones[v]
                base = c * B
                ans[table[base + c]] += x * x
                for i, j, m, y in active:
                    ans[table[t[i] + q[j] + base + m]] += 2 * x * y
                active.append((u, v, c, x))


def checkrow(a, blocks, h, coeff):
    big = a is None or a == (1,) * 8
    table, size = classes(partition(a), 4 if big else 3)
    den, lhs = left(a, h, coeff, table, size)
    ans = [0] * (size + 1)
    for block in blocks:
        if big:
            right_large(block, 8 if a is None else 9, table, ans)
        else:
            assert block[:2] == [1, 1]
            right_small(block[2], table, ans)
    # Index zero contains the terms killed by independent flips of unused inputs.
    diff = [x * R * R - y * den for x, y in zip(lhs[1:], ans[1:], strict=True)]
    margin = diff[0] - sum(map(abs, diff[1:]))
    assert margin * 10**6 >= 6 * den * R * R, (a, margin)
    return margin * 10**12 // (den * R * R)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    law = sphere8.read()
    tests = columns.read()
    assert law["scale"] == D and sum(map(abs, law["response"])) * 10**6 < 999994 * D
    coeff = expansion(law)
    assert len(coeff) == 4410
    keys = {"".join(str(i) for i in a if i): a for a in rows()}
    assert len(keys) == 143
    keys["0"] = None
    assert keys.keys() == tests.keys()
    print(
        "Independent integer enumeration and expansion",
        len(keys),
        len(coeff),
        flush=True,
    )
    passed = {}
    for j, name in enumerate(sorted(keys, key=lambda x: partition(keys[x])), 1):
        m = checkrow(keys[name], tests[name], law["response"], coeff)
        passed[name] = m
        if name in ("0", "11111111"):
            print("Comparison", name, "floor", m, flush=True)
        if not j % 12:
            print("Tests passed", j, flush=True)
    assert passed["0"] == 488497155 and passed["11111111"] == 18381727
    assert min(passed.values()) == passed["33322111"] == 6009955
    print(
        "Minimum margin floor in 10^-12 units",
        min(passed.values()),
        "at",
        min(passed, key=passed.get),
        flush=True,
    )


if __name__ == "__main__":
    main()
