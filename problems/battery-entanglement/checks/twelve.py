"""Check every integer identity for the twelve-generator moment bound.

Run python3 -B twelve.py with ordered.py and twelve.txt.gz beside this file.
The optional --search replaces the supplied witnesses by a fresh, slower search.
"""

import sys
from collections import Counter
from functools import lru_cache
from gzip import open as gzip_open
from itertools import product
from math import comb, prod
from pathlib import Path

from ordered import blocks, coefficients, require, search, signature, verify


def signed_words(size, minus, chosen):
    # Extract t^chosen in (1+t)^(size-minus) (1-t)^minus by multiplication.
    p = [1]
    for i in range(size):
        sign = -1 if i < minus else 1
        p = [x + sign * y for x, y in zip(p + [0], [0] + p)]
    return p[chosen]


signed_words = lru_cache(None)(signed_words)


def aggregate(m, masks, signs):
    sizes = tuple(mask.bit_count() for mask in masks)
    keys = [signature(z, masks) for z in signs]
    labels = list(dict.fromkeys(keys))
    pair_count = Counter()
    for v in range(1 << (m // 2)):
        w = sum(3 << (2 * i) for i in range(m // 2) if (v >> i) & 1)
        pair_count[tuple((w & mask).bit_count() for mask in masks)] += 1

    @lru_cache(None)
    def word(s):
        return [
            (-1) ** (sum(s) // 2)
            * prod(signed_words(n, i, j) for n, i, j in zip(sizes, label, s))
            for label in labels
        ]

    columns = []
    for s in product(*(range(n + 1) for n in sizes)):
        if s > tuple(n - i for n, i in zip(sizes, s)):
            continue
        if sum(s) % 2 == 0:
            if not pair_count[s]:
                columns.append(word(s))
            continue
        # Sum one anticommuting-family inequality over odd sets of counts s.
        count = prod(comb(n, i) for n, i in zip(sizes, s))
        for step in (-1, 1):
            terms = []
            for a, (i, n) in enumerate(zip(s, sizes)):
                if 0 <= i + step <= n:
                    h = s[:a] + (i + step,) + s[a + 1 :]
                    multiplicity = n - i + 1 if step == -1 else i + 1
                    terms.append((h, multiplicity))
            # Discard columns that do not vanish on the paired optimum.
            if sum(pair_count[h] * k for h, k in terms) != count:
                continue
            col = [count] * len(labels)
            for h, k in terms:
                col = [x - k * y for x, y in zip(col, word(h))]
            if any(col):
                columns.append(col)
    return keys, labels, columns


def read_witnesses(path):
    data = {}
    with gzip_open(path, "rt", encoding="ascii") as stream:
        for line in stream:
            v, scale, *terms = map(int, line.split())
            require(v not in data and len(terms) % 2 == 0, "witness format")
            data[v] = scale, list(zip(terms[::2], terms[1::2]))
    return data


def check(m, supplied):
    signs = [z for z in range(1 << (m - 1)) if (m - 2 * z.bit_count()) % 8 == 0]
    cache = {}
    count = 0
    maxden = 1
    for v, row in enumerate(coefficients(m, signs)):
        if min(row) >= 0:
            continue
        masks = blocks(v, m)
        if masks not in cache:
            cache[masks] = aggregate(m, masks, signs)
        keys, labels, cols = cache[masks]
        values = dict(zip(keys, row))
        require(all(values[key] == x for key, x in zip(keys, row)), "compression")
        d = [values[key] for key in labels]
        if supplied is not None:
            scale, weights = supplied.pop(v)
        else:
            _, scale, weights = search(cols, d)
        verify(cols, d, scale, weights)
        count += 1
        maxden = max(scale, maxden)
    require(not supplied, "unused witnesses")
    print(
        m,
        "generators,",
        len(signs),
        "sign classes,",
        1 << m,
        "coefficients,",
        count,
        "nontrivial identities, maximum scale",
        maxden,
    )


if __name__ == "__main__":
    require(
        sys.argv[1:] in ([], ["--search"]), "usage: python3 -B twelve.py [--search]"
    )
    check(
        12,
        None
        if len(sys.argv) > 1
        else read_witnesses(Path(__file__).with_suffix(".txt.gz")),
    )
