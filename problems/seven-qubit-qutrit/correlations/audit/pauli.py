"""Second integer verification in the physical Pauli basis, with no checker imports.

It expands binary tensor words and each one-site Pauli action. The rows
for detection come from convolution on four local labels for fixed X,Y.
It evaluates the polynomial at three integers instead of differentiating it.
"""

import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path


def check(b):
    if not b:
        raise ArithmeticError("failed independent identity")


def pattern(p, q):
    if p == 0:
        return 3 if q else 0
    if q == 0:
        return 2
    return 1 if q == p else 4


def tag(w):
    return tuple(sorted(w.count(j) for j in (1, 2, 3))) + (w.count(4),)


def extend(v, part):
    ans = Counter()
    for a, c in v.items():
        for j, n in part.items():
            ans[tuple(sorted((*a, j)))] += c * n
    return {w: a for w, a in ans.items() if a}


def fold(v):
    ans = Counter()
    for w, a in v.items():
        if w.count(4) % 2 == 0:
            ans[tag(w)] += a
    return ans


def subtract(a, b, s):
    for i, v in b.items():
        new = a.get(i, 0) - s * v
        if new:
            a[i] = new
        elif i in a:
            del a[i]


def remainder(row, basis):
    u = {k: Fraction(v) for k, v in row.items() if v}
    for pivot in sorted(basis, reverse=True):
        if pivot in u:
            subtract(u, basis[pivot], u[pivot])
    return u


def detection():
    rows = {}
    words = list(combinations_with_replacement(range(5), 7))
    check(len({tag(w) for w in words if w.count(4) % 2 == 0}) == 56)
    for w in words:
        if sum(j in (1, 2, 4) for j in w) > 2:
            continue
        v = {(): 3}
        for j in w:
            x, y = ((0, 0), (1, 1), (1, 0), (0, 1), (1, 2))[j]
            part = Counter()
            for p in range(4):
                anticommute = p != 0 and x != 0 and p != x
                part[pattern(p, p ^ x ^ y)] += -1 if anticommute else 1
            v = extend(v, part)
        q = fold(v)
        if w.count(4) % 2 == 0:
            q[tag(w)] -= 128
        u = remainder(q, rows)
        if u:
            j = max(u)
            rows[j] = {k: v / u[j] for k, v in u.items()}
    check(len(rows) == 37)
    return rows


def pauli(p, b):
    """i^phase X^x Z^z on a single computational bit, order I,X,Z,Y."""
    x, z = p & 1, p >> 1
    return b ^ x, x * z + 2 * b * z


def phase(p, q):
    x, z = p & 1, p >> 1
    y, w = q & 1, q >> 1
    return x * z + y * w + 2 * z * y - (x ^ y) * (z ^ w)


@lru_cache(None)
def site(kind):
    # The test vectors are explicit, in binary order from 000 to 111.
    test = (
        (0, 1, -1, 0, 0, 0, 0, 0),
        (0, 1, 1, 0, -2, 0, 0, 0),
        (1, 0, 0, 0, 0, 0, 0, 0),
    )
    result = [Counter() for _ in range(5)]
    for p, q, j in product(range(4), range(4), range(8)):
        x, y, z = j // 4, j // 2 % 2, j % 2
        a, u = pauli(p, y if kind == "b" else x)
        b, v = pauli(q, x if kind == "b" else y)
        c, w = pauli(p ^ q, z)
        i = 4 * a + 2 * b + c
        r = u + v + w - phase(p, q)
        if kind == "b":
            bra = 4 * (1 - x) + 2 * b + c
            ket = 4 * (1 - a) + 2 * y + z
            r += 2 * (a + x)
        else:
            check(kind == "a")
            bra, ket = i, j
        check(r % 2 == 0)
        for idx, (f, g) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1), (2, 2))):
            result[idx][pattern(p, q)] += (
                (1 if r % 4 == 0 else -1) * test[f][bra] * test[g][ket]
            )
    return result


@lru_cache(None)
def monomial(kind, counts):
    p = {(): 1}
    for n, x in zip(counts, site(kind)):
        for _ in range(n):
            p = extend(p, x)
    return fold(p)


@lru_cache(None)
def words(r, k):
    entries = []
    for t in product((0, 1), repeat=r):
        if all(t[2 * i] != t[2 * i + 1] for i in range(k)):
            entries.append((t, sum(t[2 * k :]), (-1) ** sum(t[: 2 * k : 2])))
    parts = Counter()
    for (x, i, a), (y, j, b) in product(entries, repeat=2):
        codes = tuple(2 * f + g for f, g in zip(x, y))
        key = tuple(codes.count(h) for h in range(4)) + (7 - r,)
        parts[i, j, key] += a * b
    return tuple(
        (i, j, key, a // 2**k)
        for (i, j, key), a in parts.items()
        if a and divisible(a, 2**k)
    )


def divisible(a, b):
    check(a % b == 0)
    return True


def add_test(v, key, data, n, t):
    if isinstance(key, list):
        kind, r, k = key
        a, b = data
        check(0 <= 2 * k <= r <= 7 and len(b) == r - 2 * k + 1)
        check(not a or len(a) == len(b))
        if a:
            vector = [p + t * q for p, q in zip(a, b)]
        else:
            vector = b
            n *= t * (1 - t)
        for i, j, counts, h in words(r, k):
            coeff = n * vector[i] * vector[j] * h
            if coeff:
                for name, m in monomial(kind, counts).items():
                    v[name] += m * coeff
    elif key == "U":
        p, q = data
        v[0, 0, 1, 0] += n * 15 * p * p * t * t * 21
        v[0, 0, 3, 0] += n * 7 * q * q * t * t * 945
        v[0, 1, 2, 0] += n * 14 * p * q * t * mult((0, 1, 2, 0)) // 6
    elif key == "T":
        (s,) = data
        check(s in (-1, 1))
        v[0, 0, 3, 0] += n * 17 * t * t * 945
        for j in ((1, 1, 2, 0), (0, 0, 1, 2)):
            v[j] += n * 6 * t * s * mult(j) // 3
    else:
        check(key == "D")
        s, h = data
        check(s in (-1, 1) and h in range(3))
        n *= (1, t, 1 - t)[h]
        v[0, 0, 2, 0] += n * 3 * t * 189
        v[1, 1, 1, 0] -= n * 8 * mult((1, 1, 1, 0)) // 6
        v[0, 0, 0, 2] -= n * 6 * s * mult((0, 0, 0, 2)) // 6


def mult(u):
    j = 7
    v = len(set(permutations(u[:3])))
    for k, n in zip(u, (3, 3, 3, 6)):
        v *= comb(j, k) * n**k
        j -= k
    return v


def main():
    f = Path(__file__).resolve().parents[1] / "checks" / "proof.json"
    c = json.loads(f.read_bytes())
    g, h, k = c["coefficients"]
    check(g > 0 and k > 0 and 3333 * h == 10000 * (g + k))
    rows = detection()
    for t in (0, 1, -1):
        v = Counter(
            {(0, 0, 0, 0): -k * t * t, (0, 0, 1, 0): h * t * 21, (0, 0, 2, 0): -g * 189}
        )
        for n, key, *data in c["tests"]:
            check(n > 0)
            add_test(v, key, data, n, t)
        check(all(type(a) is int for a in v.values()))
        check(not remainder(v, rows))
    print("Explicit Pauli matrices and binary words passed at 0, 1 and -1.")
    print(len(rows), "pivots from fixed Pauli pairs,", len(c["tests"]), "terms.")


if __name__ == "__main__":
    main()
