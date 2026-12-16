"""Separate verification using sign characters, cone intersections and rational extrema."""

import json
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")

N = range(5)
P = list(combinations(N, 2))
SIGNS = [t for t in product((1, -1), repeat=5) if sum(t) in (5, 1, -3)]
NORMAL = SIGNS + [tuple(int(i == j) * s for i in N) for s in (1, -1) for j in N]
WEIGHT = 2**31
TEMPLATES = [
    (16, 21),
    (0, 21, 22, 23, 24, 25),
    (0, 12, 23, 23, 24, 24, 25, 25),
    (0, 15, 25, 25),
    (0, 6, 10, 12, 24, 24, 24, 24, 25, 25, 25, 25),
    (0, 6, 10, 13, 24, 24, 25, 25),
    (0, 1, 14, 15),
    (0, 3, 5, 9, 14, 14, 25, 25),
    (0, 1, 2, 4, 8, 15, 15, 15),
]


def inner(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def primitive(word):
    for i in word:
        if i:
            q = gcd(*word) * (1 if i > 0 else -1)
            return tuple(x // q for x in word)
    return ()


def perpendicular():
    # Null vector by polynomial convolution in the exterior algebra.
    rays = set()
    for group in combinations(SIGNS, 4):
        u = {0: 1}
        for word in group:
            w = {}
            for m, b in u.items():
                for i, x in enumerate(word):
                    if (m >> i) & 1:
                        continue
                    key = m + (1 << i)
                    w[key] = w.get(key, 0) + b * x * (-1) ** ((m >> i).bit_count())
            u = {m: b for m, b in w.items() if b}
        ray = primitive([(-1) ** i * u.get(31 ^ (1 << i), 0) for i in N])
        if ray:
            assert all(inner(w, ray) == 0 for w in group)
            rays.add(ray)
    assert len(rays) == 140
    return rays


def characters():
    # Each entry encodes an inequality z.r >= c + q.d + w*norm/sqrt(2).
    slots = [{} for _ in NORMAL]
    for i, u in enumerate(SIGNS):
        slots[i][0] = (-1, tuple(-u[j] * u[k] for j, k in P), 0, ())
    for a in perpendicular():
        values = [abs(inner(a, c)) for c in SIGNS]
        support = sum(x != 0 for x in a)
        w = {2: 1, 4: 2, 5: 4}[support]

        def average(t, values=values, w=w):
            v, r = divmod(inner(t, values) * w, 16)
            assert r == 0
            return v

        offset = average([1] * 16)
        p = tuple(average([c[j] * c[k] for c in SIGNS]) for j, k in P)
        z = tuple(average([c[j] for c in SIGNS]) for j in N)
        if support == 2:
            assert offset == 1 and sum(map(abs, p)) == 1 and not any(z)
            assert p == tuple(a[j] * a[k] for j, k in P)
            continue
        row = NORMAL.index(z)
        if support == 4:
            assert row >= 16 and max(map(abs, a)) == 1
            # Orient the missing coordinate using z and order by the other signs.
            key = tuple(-t for t in a)
        else:
            assert row < 16 and sum(map(abs, a)) == 6
            key = 1 + tuple(map(abs, a)).index(2)
        assert key not in slots[row]
        slots[row][key] = (-offset, tuple(-t for t in p), w, a)
    assert [len(q) for q in slots] == [6] * 16 + [4] * 10
    return [[q[k] for k in sorted(q)] for q in slots]


def stepwise():
    # Insert the five equations one at a time, cancelling opposite residuals.
    base = {1 << j: (j,) for j in range(26)}
    for i in N:
        l, h = [], []
        keep = {}
        for mask, word in base.items():
            a = sum(NORMAL[j][i] for j in word)
            if a < 0:
                l.append((mask, -a, word))
            elif a > 0:
                h.append((mask, a, word))
            else:
                keep[mask] = word
        pools = [{} for _ in range(i + 3)]
        for m, p, u in l:
            for n, q, v in h:
                tag = m | n
                size = tag.bit_count()
                if size <= i + 2 and tag not in pools[size]:
                    pools[size][tag] = (p, u, q, v)
        for pool in pools:
            for tag, (p, u, q, v) in pool.items():
                # Non-minimal supports cannot give extreme rays.
                if any(tag & x == x for x in keep):
                    continue
                t = u * q + v * p
                g = gcd(*(t.count(k) for k in set(t)))
                keep[tag] = tuple(sorted(t)[::g])
        base = keep
    r = set(base.values())
    assert len(r) == 477
    return r


def alternatives():
    rows = characters()
    deps = stepwise()
    print("Rebuilt 140 normal rays and 477 positive dependences.", flush=True)
    group = []
    names = {u: i for i, u in enumerate(NORMAL)}
    for perm in permutations(N):
        for s in SIGNS:

            def act(u, perm=perm, s=s):
                word = [0] * 5
                for j, i in enumerate(perm):
                    word[i] = s[j] * u[j]
                return tuple(word)

            group.append(([names[act(u)] for u in NORMAL], act))
    all_images = set()
    for template in TEMPLATES:
        order = sorted(set(template))
        stabilizer = []
        for mapping, act in group:
            to = tuple(sorted(mapping[j] for j in template))
            all_images.add(to)
            if to != template:
                continue
            recipe = []
            for i in order:
                j = mapping[i]
                costs = [r[3] for r in rows[j]]
                indexes = [
                    costs.index(primitive(act(x)) if x else ())
                    for _, _, _, x in rows[i]
                ]
                recipe.append((order.index(j), indexes))
            stabilizer.append(recipe)
        seen = set()
        for z in product(*(range(len(rows[j])) for j in order)):
            if z in seen:
                continue
            for recipe in stabilizer:
                u = [0] * len(z)
                for k, (j, ids) in enumerate(recipe):
                    u[j] = ids[z[k]]
                seen.add(tuple(u))
            vec = [0] * 10
            base = 0
            roots = []
            for j, t in zip(order, z):
                r = template.count(j)
                b, h, w, x = rows[j][t]
                base += r * b
                vec = [a + r * c for a, c in zip(vec, h)]
                if w:
                    roots.append((r * w, x))
            yield base, tuple(vec), roots
    assert all_images == deps


@lru_cache(None)
def signs_pairs(u):
    if not u:
        return {(0,) * 10}
    out = set()
    for j in range(1, len(u)):
        i, a = u[0]
        k, b = u[j]
        if i == k:
            continue
        h = P.index(tuple(sorted((i, k))))
        for t in signs_pairs(u[1:j] + u[j + 1 :]):
            row = list(t)
            row[h] += a * b
            out.add(tuple(row))
    return out


def triangles(b, v, roots):
    ((w, x),) = roots
    terms = tuple((j, 1 if x[j] > 0 else -1) for j in N for _ in range(abs(x[j])))
    assert len(terms) * w == -2 * b
    assert tuple(F(-y, w) for y in v) in signs_pairs(terms)


def minors(A):
    # Direct integer determinant on every leading square.
    for n in range(1, 6):
        accum = {0: 1}
        for i in range(n):
            z = {}
            for subset, x in accum.items():
                for j in range(n):
                    h = subset | (1 << j)
                    if h != subset:
                        y = x * A[i][j]
                        z[h] = z.get(h, 0) + (
                            -y if (subset >> j).bit_count() % 2 else y
                        )
            accum = z
        assert accum[(1 << n) - 1] > 0


def quadratic_max(a, b, left, right):
    # Half-lines are tested separately, in rational arithmetic.
    ans = max((a * left + b) * left, (a * right + b) * right)
    if a < 0 and 2 * a * right <= -b <= 2 * a * left:
        ans = max(ans, F(-b * b, 4 * a))
    return ans


def price(b, v, roots, leaf, box):
    h = len(roots)
    assert len(leaf) == h + 16
    G = [[0] * 5 for _ in N]
    n = h + 1
    for i in N:
        for j in range(i + 1):
            G[i][j] = G[j][i] = leaf[n]
            n += 1
    minors(G)
    total = b * WEIGHT + sum(G[j][j] for j in N)
    lin = [2 * G[j][k] for j, k in P]
    for (w, word), p in zip(roots, leaf[1 : h + 1]):
        assert p > 0
        total += F((w * WEIGHT) ** 2, 4 * p) + F(p * inner(word, word), 2)
        lin = [a + p * word[j] * word[k] for a, (j, k) in zip(lin, P)]
    for i, (left, right) in enumerate(box):
        a = v[i] * (WEIGHT // 8)
        y = lin[i] + v[i] * (WEIGHT // 2)
        tests = []
        if left < 0:
            tests.append(quadratic_max(-a, y, left, min(0, right)))
        if right > 0:
            tests.append(quadratic_max(a, y, max(0, left), right))
        total += max(tests)
    assert total < 0
    return total


def main():
    data = json.loads((Path(__file__).parent / "pentagon.json").read_bytes())
    used = direct = 0
    high = -(10**99)
    for case, program in zip(alternatives(), data, strict=True):
        if not program:
            triangles(*case)
            direct += 1
            continue
        code = iter(program)

        def rebuild(box, code=code, case=case):
            nonlocal used, high
            row = next(code)
            assert all(type(x) is int for x in row)
            if row[0] == 0:
                high = max(high, price(*case, row, box))
                used += 1
                return
            assert len(row) == 1 and 1 <= row[0] <= 10
            j = row[0] - 1
            lo, hi = box[j]
            mid = (lo + hi) / 2
            rebuild(box[:j] + [(lo, mid)] + box[j + 1 :])
            rebuild(box[:j] + [(mid, hi)] + box[j + 1 :])

        rebuild([(F(-1), F(1))] * 10)
        assert next(code, None) is None
    print("Analytic cases", direct, "rational boxes", used)
    print("Largest upper rounded up in units of 2^-31", -(-high // 1))
    print("Independent five-column verification passed.")


if __name__ == "__main__":
    main()
