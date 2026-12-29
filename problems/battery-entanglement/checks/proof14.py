"""Exact ordered Clifford certificate. Python 3.11+ and NumPy.

The witnesses are integer linear combinations. Search is not needed for verification.
"""

import gzip
from functools import lru_cache
from itertools import combinations_with_replacement, pairwise, product
from math import comb, gcd, prod
from pathlib import Path

import numpy as np


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def read_witnesses(path):
    supplied = {}
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="ascii") as f:
        for line in f:
            v, scale, *weights = map(int, line.split())
            require(v not in supplied and len(weights) % 2 == 0, "record")
            supplied[v] = scale, list(zip(weights[::2], weights[1::2]))
    return supplied


def flips(v, m):
    """Binary nonzero evaluations of G_v, separated by their signs."""
    positive, negative = [v], []
    stack = []
    for i in range(m):
        if (v >> i) & 1:
            stack.append(i)
        elif stack:
            pair = (1 << stack.pop()) | (1 << i)
            extra = [w ^ pair for w in negative]
            negative.extend(w ^ pair for w in positive)
            positive.extend(extra)
    return positive[1:], negative


def coefficients(m, signs, pop):
    """Compute d_v on every allowed sign class by forward substitution."""
    require(2 <= m <= 14 and not m % 2, "size")
    rows = np.empty((1 << m, len(signs)), dtype=np.int32)
    # Integer real parts of (1+i)^(k-r) (1-i)^r.
    table = np.array(
        [
            [
                (1 << (k // 2)) * (1, 1, 0, -1, -1, -1, 0, 1)[(k - 2 * r) % 8]
                for r in range(m + 1)
            ]
            for k in range(m + 1)
        ],
        dtype=np.int32,
    )
    odd = sum(1 << i for i in range(0, m, 2))
    for v in range(len(rows)):
        paired = 1 << (v & (v >> 1) & odd).bit_count()
        rows[v] = paired - table[v.bit_count(), pop[v & signs]]
    # Track an upper bound for the absolute value of every partial entry.
    limit = np.iinfo(np.int32).max
    bounds = np.full(len(rows), 2 << (m // 2), dtype=np.int64)
    for v, row in enumerate(rows):
        positive, negative = flips(v, m)
        next_rows = positive + negative
        if not next_rows:
            continue
        require(
            min(next_rows) > v and len(set(next_rows)) == len(next_rows),
            "triangularity",
        )
        # The old and added entries have absolute values <= limit. The bound
        # addition is in 64 bits, before the guarded 32-bit vector update.
        bounds[next_rows] += np.max(np.abs(row))
        require(np.max(bounds[next_rows]) <= limit, "coefficient bound")
        rows[positive] -= row
        rows[negative] += row
    return rows


def blocks(v, m):
    ends = [0] + [i + 1 for i in range(m - 1) if (v >> i) & 3 == 1] + [m]
    return tuple((1 << b) - (1 << a) for a, b in pairwise(ends))


@lru_cache(None)
def signed_coeffs(n):
    """[t^h] (1-t)^i (1+t)^(n-i), indexed by i and h."""
    return np.array(
        [
            [
                sum(
                    (-1) ** j * comb(i, j) * comb(n - i, h - j)
                    for j in range(min(i, h) + 1)
                )
                for h in range(n + 1)
            ]
            for i in range(n + 1)
        ],
        dtype=np.int64,
    )


def aggregate(m, masks, signs, pop):
    sizes = tuple(mask.bit_count() for mask in masks)
    # Encode block counts lexicographically in the mixed radices n_a+1.
    code = np.zeros(len(signs), dtype=np.int64)
    for mask, n in zip(masks, sizes):
        code = code * (n + 1) + pop[signs & mask]
    counts = list(product(*(range(n + 1) for n in sizes)))
    code = np.minimum(code, len(counts) - 1 - code)
    first = list(dict.fromkeys(code.tolist()))
    position = {key: j for j, key in enumerate(first)}
    index = np.array([position[t] for t in code.tolist()])
    representatives = np.zeros(len(first), dtype=np.int64)
    representatives[index] = np.arange(len(index))
    require(
        np.array_equal(index[representatives], np.arange(len(first))),
        "class assignment",
    )
    labels = [counts[t] for t in first]
    # Count whole-pair subsets. These counts only determine which columns
    # the witness numbering skips. Skipping an inequality is harmless.
    paired = {}
    for v in range(1 << (m // 2)):
        word = sum(3 << (2 * j) for j in range(m // 2) if (v >> j) & 1)
        key = tuple((mask & word).bit_count() for mask in masks)
        paired[key] = paired.get(key, 0) + 1
    # Each entry is a signed sum of <= 2^m characters. Each star sum
    # has at most m times that many terms. All are safe in signed 64 bits.
    even = [s for s in counts if sum(s) % 2 == 0]
    ids = {s: i for i, s in enumerate(even)}
    Q = np.ones((len(even), len(labels)), dtype=np.int64)
    Q[[sum(s) % 4 == 2 for s in even]] *= -1
    for a, n in enumerate(sizes):
        selected = np.array([s[a] for s in even])
        minus = np.array([r[a] for r in labels])
        Q *= signed_coeffs(n)[minus[None, :], selected[:, None]]
    C = []
    for s in counts:
        if s > tuple(n - i for n, i in zip(sizes, s)):
            continue
        if sum(s) % 2 == 0:
            if not paired.get(s):
                C.append(Q[ids[s]])
            continue
        count = prod(comb(n, i) for n, i in zip(sizes, s))
        for step in (-1, 1):
            terms = []
            for a, (i, n) in enumerate(zip(s, sizes)):
                if 0 <= i + step <= n:
                    h = s[:a] + (i + step,) + s[a + 1 :]
                    terms.append((h, n - i + 1 if step == -1 else i + 1))
            if sum(paired.get(h, 0) * k for h, k in terms) != count:
                continue
            col = np.full(len(labels), count, dtype=np.int64)
            for h, k in terms:
                col -= k * Q[ids[h]]
            if np.any(col):
                C.append(col)
    cols = np.array(C, dtype=np.int64).reshape((len(C), len(labels)))
    return index, representatives, labels, cols


def projected(m, masks, labels):
    """Sum the projected covariance tests over ordered distinct triples."""
    sizes = [block.bit_count() for block in masks]
    columns = []
    for a, b in combinations_with_replacement(range(len(sizes)), 2):
        for c in range(len(sizes)):
            col = []
            for r in labels:
                count = 0
                for sign in (-1, 1):
                    ni = sizes[a] - r[a] if sign == 1 else r[a]
                    nj = r[b] if sign == 1 else sizes[b] - r[b]
                    rest = sizes[c] - 2 * r[c] - sign * (a == c) + sign * (b == c)
                    count += 2 * ni * nj * rest
                col.append((m - 2 * sum(r)) * count)
            divisor = gcd(*col)
            if divisor:
                columns.append([x // divisor for x in col])
    return np.array(columns, dtype=np.int64).reshape((len(columns), len(labels)))


def verify(d, cols, scale, weights):
    n = len(d)
    require(
        scale > 0 and all(0 <= j < len(cols) + n and b >= 0 for j, b in weights),
        "signs",
    )
    # Check bounds in unbounded Python integers before any NumPy arithmetic.
    limit = int(np.iinfo(np.int64).max)
    left_bound = scale * int(max(abs(d)))
    largest = max(1, int(np.max(np.abs(cols), initial=0)))
    right_bound = largest * sum(b for j, b in weights)
    if max(left_bound, right_bound) > limit:
        d = d.astype(object)
        cols = cols.astype(object)
    total = np.zeros(n, dtype=d.dtype)
    for j, b in weights:
        if j < n:
            total[j] += b
        else:
            total += b * cols[j - n]
    require(np.array_equal(total, scale * d), "integer identity")


def check(m, supplied):
    full = (1 << m) - 1
    pop = np.array([v.bit_count() for v in range(1 << m)], dtype=np.int64)
    signs = np.array(
        [z for z in range(1 << (m - 1)) if (m - 2 * z.bit_count()) % 8 == 0]
    )
    rev = np.array([int(f"{v:0{m}b}"[::-1], 2) for v in range(1 << m)])
    sign_index = {int(z): i for i, z in enumerate(signs)}
    reflected = np.array([sign_index[min(z, z ^ full)] for z in rev[signs]])
    cache = {}
    used = set()
    count = positive = extra = 0
    largest_scale = 1
    for v, row in enumerate(coefficients(m, signs, pop)):
        if np.min(row) >= 0:
            positive += 1
            continue
        w = min(v, full ^ int(rev[v]))
        masks = blocks(w, m)
        if masks not in cache:
            cache[masks] = aggregate(m, masks, signs, pop)
        index, representatives, labels, cols = cache[masks]
        values = row if w == v else row[reflected]
        d = values[representatives].astype(np.int64)
        require(np.array_equal(d[index], values), "compression")
        # For a reflected word use the same nonnegative inequalities with
        # reversed coordinates. Verify each vector directly, including scale.
        scale, weights = supplied[w]
        shift = v.bit_count() - m // 2 if w != v else 0
        scale <<= max(0, -shift)
        if shift > 0:
            weights = [(i, b << shift) for i, b in weights]
        if max(j for j, _ in weights) >= len(d) + len(cols):
            cols = np.vstack([cols, projected(m, masks, labels)])
            extra += 1
        verify(d, cols, scale, weights)
        used.add(w)
        count += 1
        largest_scale = max(largest_scale, scale)
    require(used == set(supplied), "unused record")
    require(positive + count == 1 << m, "coverage")
    print(
        m,
        "generators,",
        len(signs),
        "sign classes,",
        count,
        "identities,",
        positive,
        "pointwise,",
        extra,
        "projected,",
        len(used),
        "records,",
        largest_scale,
        "max scale",
    )


if __name__ == "__main__":
    # The ancillary directory in the typesetting source archive stores plain text.
    data = Path(__file__).with_name("fourteen.txt.gz")
    check(14, read_witnesses(data if data.is_file() else data.with_suffix("")))
