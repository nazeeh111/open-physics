"""Ordinary word tensors for the physical lower forms.

Each integer probe is first expanded on ordered products of the actual
vectors of Section 4. Letter sums are computed from the Pauli action on
three bits. Only after forming outer products are positions collected.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import prod


def category(x, y, h):
    return tuple(0 if a == 0 else 2 if h == 3 and a == 3 else 1 for a in (x, y, x ^ y))


LETTERS = {
    h: sorted({category(a, b, h) for a, b in product(range(4), repeat=2)})
    for h in (2, 3)
}


def digit(x, y, h):
    return LETTERS[h].index(category(x, y, h))


def sign(s):
    return (-1) ** sum(x > y for j, y in enumerate(s) for x in s[:j])


@lru_cache(None)
def basis(n, shape):
    h = len(shape)
    a, b, c = shape[0] - shape[1], shape[1] - shape[-1], shape[-1]
    assert min(a, b, c) >= 0 and (not b or h == 3) and sum(shape) <= n
    alternating = [(q, sign(q)) for q in permutations(range(h))]
    out = []
    for u in combinations_with_replacement(range(h), a):
        for v in combinations_with_replacement(range(h), b):
            w = {}
            for x, y in product(
                sorted(set(permutations(u))), sorted(set(permutations(v)))
            ):
                choices = [((i + 1) % 3, (i + 2) % 3) for i in y]
                for terms in product(*[(q, q[::-1]) for q in choices]):
                    f = prod(sign((i, *st)) for i, st in zip(y, terms))
                    for det in product(alternating, repeat=c):
                        s = x + sum(terms, ())
                        d = f
                        for row, g in det:
                            s += row
                            d *= g
                        # Site order does not matter after summing within a group.
                        p = (-1,) * (n - len(s)) + s
                        assert len(p) == n and p not in w
                        w[p] = d
            out.append(tuple(w.items()))
    return tuple(out)


@lru_cache(None)
def cell(h, a, b):
    return tuple(sorted(0 if x == -1 else 1 + h * x + y for x, y in zip(a, b)))


def aggregate(r, tests):
    out = {k: defaultdict(int) for k in "abch"}
    for lab, z, c in tests:
        if lab[0] == "sq":
            continue
        left = basis(r, tuple(lab[1:4]))
        right = basis(7 - r, tuple(lab[4:]))
        assert len(z) == len(left) * len(right) and c > 0
        u = Counter()
        for x, (ls, rs) in zip(z, product(left, right)):
            if x:
                for a, f in ls:
                    for b, g in rs:
                        u[a, b] += x * f * g
        pairs = [(a, b, w) for (a, b), w in u.items() if w]
        target = out[lab[0]]
        for a, b, x in pairs:
            # The physical test scale is N = 2^7, also for the global row.
            q = 128 * c * x
            for a1, b1, x1 in pairs:
                target[cell(3, a, a1), cell(2, b, b1)] += q * x1
    return out


def apply(p, x):
    # Row index and phase exponent of P|x> in powers of i.
    return x ^ int(p in (1, 2)), int(p == 2) + 2 * x * int(p in (2, 3))


def bits(x):
    return ((x // 4) % 2, (x // 2) % 2, x % 2)


def local(h, order, flip):
    dirs = [{0: 1}] + (
        [{1: 1}, {2: 1}, {4: 1}] if h == 3 else [{1: 1, 2: -1}, {1: 1, 2: 1, 4: -2}]
    )
    codes = [(0, 0)] + list(product(range(1, h + 1), repeat=2))
    out = []
    for a, b in codes:
        t = Counter()
        for u, m in dirs[a].items():
            for v, n in dirs[b].items():
                i = list(bits(u))
                j = list(bits(v))
                scale = m * n
                if flip:
                    i[0], j[0] = 1 - j[0], 1 - i[0]
                    if i[0] != j[0]:
                        scale = -scale
                y = [j[o] for o in order]
                for p, q in product(range(4), repeat=2):
                    # Apply P tensor Q tensor (QP) after the permutation.
                    d, x = apply(p, y[0])
                    e, z = apply(q, y[1])
                    f, a1 = apply(p, y[2])
                    g, a2 = apply(q, f)
                    if i != [d, e, g]:
                        continue
                    phase = (x + z + a1 + a2) % 4
                    assert phase in (0, 2)
                    t[digit(p, q, h)] += scale * (1 - phase)
        out.append({v: x for v, x in t.items() if x})
    return out


def substitute(h, order, flip):
    rows = local(h, order, flip)

    @lru_cache(None)
    def expand(word):
        if not word:
            return {(): 1}
        out = defaultdict(int)
        for a, c in expand(word[:-1]).items():
            for b, d in rows[word[-1]].items():
                out[tuple(sorted((*a, b)))] += c * d
        return {v: t for v, t in out.items() if t}

    return expand


def transform(G):
    # Collect the six permutation/transposition combinations in the four tests.
    terms = [
        ("012", {"a": 1}, False),
        ("012", {"c": 8, "h": 3}, True),
        ("102", {"b": 1, "c": -3, "h": -1}, True),
        ("210", {"c": -3}, True),
        ("120", {"c": 1}, True),
        ("201", {"c": 1}, True),
    ]
    out = defaultdict(int)
    for word, combination, flip in terms:
        order = tuple(map(int, word))
        left, right = (substitute(h, order, flip) for h in (3, 2))
        row = defaultdict(int)
        for k, j in combination.items():
            for ab, v in G[k].items():
                row[ab] += j * v
        mid = defaultdict(int)
        for (a, b), v in row.items():
            if v:
                for y, t in right(b).items():
                    mid[a, y] += t * v
        for (a, y), v in mid.items():
            if v:
                for x, t in left(a).items():
                    out[x, y] += t * v
    return out


def canonical(a, b):
    r = len(a)
    word = [LETTERS[3][i] for i in a] + [LETTERS[2][i] for i in b]
    if sum(all(row) for row in word) % 2 or any(
        sum(v[j] == 1 for v in word[:r]) % 2 for j in range(3)
    ):
        return None
    keys = []
    for perm in permutations(range(3)):
        for shift in [(0, 0, 0), (2, 2, 0), (2, 0, 2), (0, 2, 2)] if r else [(0, 0, 0)]:
            t = [tuple(abs(v[j] - shift[j]) for j in perm) for v in word[:r]]
            y = [tuple(v[j] for j in perm) for v in word[r:]]
            keys.append(
                "".join(str(LETTERS[3].index(h)) for h in sorted(t))
                + "".join(str(LETTERS[2].index(h)) for h in sorted(y))
            )
    return min(keys)


def lower(r, data):
    row = transform(aggregate(r, data["tests"]))

    def add(s, c):
        d = tuple(map(int, s))
        row[tuple(sorted(d[:r])), tuple(sorted(d[r:]))] += 128 * c

    for lab, v, c in data["tests"]:
        if lab[0] == "sq":
            assert v == [1]
            add(lab[1], c)
    for name, c in data["neg"]:
        x = [
            next(p for p in range(4) if digit(p, p, 3 if i < r else 2) == int(t))
            for i, t in enumerate(name)
        ]
        assert sum(bool(p) for p in x) <= 2 and sum(p in (1, 2) for p in x[:r]) % 2 == 0
        add(name, c)
        for y in product(range(4), repeat=7):
            phase = (-1) ** sum(bool(u and v and u != v) for u, v in zip(x, y))
            a = tuple(sorted(digit(p, p, 3) for p in y[:r]))
            b = tuple(sorted(digit(p, p, 2) for p in y[r:]))
            row[a, b] -= 3 * c * phase
    if not r:
        z, d, n = data["cap"]
        add("0000000", -n * z)
        add("0000033", 189 * d * z)
    out = Counter()
    for (a, b), x in row.items():
        if x:
            k = canonical(a, b)
            if k:
                out[k] += x
    return {k: v for k, v in sorted(out.items()) if v}
