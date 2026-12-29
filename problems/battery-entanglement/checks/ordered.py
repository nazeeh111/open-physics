"""Integer certificates for the ordered Clifford moment inequality.

Run python3 -B ordered.py. No external packages or floating point required.
Positions are numbered from zero, starting at the least significant bit.
"""

from functools import lru_cache
from itertools import pairwise, product
from math import comb, gcd, lcm, prod


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def reversals(word, m):
    """Nonzero binary evaluations of the nonnegative basis product G_word."""
    terms = [(word, 1)]
    stack = []
    for i in range(m):
        if (word >> i) & 1:
            stack.append(i)
        elif stack:
            mask = (1 << stack.pop()) | (1 << i)
            terms.extend([(v ^ mask, -sign) for v, sign in terms])
    return terms[1:]


def coefficients(m, signs):
    # At a binary vertex with k ones, r of whose signs are negative,
    # the product (1+i)^(k-r) (1-i)^r has this integer real part.
    def real_part(k, r):
        return (1 << (k // 2)) * (1, 1, 0, -1, -1, -1, 0, 1)[(k - 2 * r) % 8]

    rows = []
    for v in range(1 << m):
        k = v.bit_count()
        pairs = sum((v >> i) & 3 == 3 for i in range(0, m, 2))
        rows.append([(1 << pairs) - real_part(k, (v & z).bit_count()) for z in signs])
    # Forward substitution, using the triangular binary evaluation matrix.
    for v, row in enumerate(rows):
        for w, sign in reversals(v, m):
            require(w > v, "triangularity")
            rows[w] = [a - sign * b for a, b in zip(rows[w], row)]
    return rows


def blocks(v, m):
    """Split after every adjacent occurrence of 10 in coordinate order."""
    ends = [0] + [i + 1 for i in range(m - 1) if (v >> i) & 3 == 1] + [m]
    return tuple((1 << b) - (1 << a) for a, b in pairwise(ends))


def signature(z, masks):
    count = tuple((z & mask).bit_count() for mask in masks)
    return min(count, tuple(mask.bit_count() - i for mask, i in zip(masks, count)))


@lru_cache(None)
def krawtchouk(n, i, j):
    return sum(
        (-1) ** h * comb(i, h) * comb(n - i, j - h) for h in range(min(i, j) + 1)
    )


def aggregate(masks, signs):
    """Columns with nonnegative expectation on the compressed sign classes."""
    keys = [signature(z, masks) for z in signs]
    labels = list(dict.fromkeys(keys))
    sizes = tuple(mask.bit_count() for mask in masks)

    @lru_cache(None)
    def word_column(s):
        return [
            (-1) ** (sum(s) // 2)
            * prod(krawtchouk(n, i, h) for n, i, h in zip(sizes, row, s))
            for row in labels
        ]

    columns = []
    for s in product(*(range(n + 1) for n in sizes)):
        # Complements have equal values. Omit word classes meeting the
        # paired stabilizer to shorten the optional ten-generator search.
        if (
            sum(s) % 2 == 0
            and s <= tuple(n - h for n, h in zip(sizes, s))
            and not any(signature(w, masks) == s for w in paired(sizes))
        ):
            columns.append(word_column(s))
    # Sum the covariance row bounds over each block.
    for a, n in enumerate(sizes):
        col = [n] * len(labels)
        for b, count in enumerate(sizes):
            if a == b and count == 1:
                continue
            s = tuple(int(i == a) + int(i == b) for i in range(len(sizes)))
            col = [x - (1 + (a == b)) * y for x, y in zip(col, word_column(s))]
        columns.append(col)
    return keys, labels, columns


@lru_cache(None)
def paired(sizes):
    k = sum(sizes) // 2
    return [sum(3 << (2 * i) for i in range(k) if (v >> i) & 1) for v in range(1 << k)]


def search(columns, d):
    """Integer row operations find a nonnegative solution of [I C] x = d."""
    n = len(d)
    table = [
        [int(i == j) for j in range(n)] + [c[i] for c in columns] + [d[i]]
        for i in range(n)
    ]
    basis = list(range(n))
    for step in range(30000):
        i = min(
            (k for k in range(n) if table[k][-1] < 0),
            key=lambda k: basis[k],
            default=None,
        )
        if i is None:
            break
        row = table[i]
        j = next((h for h in range(n + len(columns)) if row[h] < 0), None)
        require(j is not None, "coefficient outside cone")
        p = -row[j]
        for k, old in enumerate(table):
            if k == i or not old[j]:
                continue
            new = [p * x + old[j] * y for x, y in zip(old, row)]
            g = gcd(*new)
            table[k] = new if g == 1 else [x // g for x in new]
        table[i] = [-x for x in row]
        basis[i] = j
    else:
        raise ArithmeticError("pivot budget")
    scale = lcm(*(row[j] for row, j in zip(table, basis)))
    weights = [
        (j, row[-1] * (scale // row[j])) for row, j in zip(table, basis) if row[-1]
    ]
    return step, scale, weights


def verify(columns, d, scale, weights):
    """Only this exact identity is needed from the preceding search."""
    require(scale > 0, "positive scale")
    n = len(d)
    result = [0] * n
    for j, value in weights:
        require(0 <= j < n + len(columns) and value >= 0, "nonnegative integer weights")
        if j < n:
            result[j] += value
        else:
            result = [x + value * y for x, y in zip(result, columns[j - n])]
    require(result == [scale * x for x in d], "integer identity")


def check(m):
    signs = [z for z in range(1 << (m - 1)) if (m - 2 * z.bit_count()) % 8 == 0]
    cache = {}
    count = steps = 0
    maxden = 1
    for v, row in enumerate(coefficients(m, signs)):
        if min(row) >= 0:
            continue  # Already a sum of coordinate unit vectors.
        masks = blocks(v, m)
        if masks not in cache:
            cache[masks] = aggregate(masks, signs)
        keys, labels, columns = cache[masks]
        values = dict(zip(keys, row))
        require(all(values[key] == x for key, x in zip(keys, row)), "compression")
        d = [values[key] for key in labels]
        step, scale, weights = search(columns, d)
        verify(columns, d, scale, weights)
        steps += step
        maxden = max(scale, maxden)
        count += 1
    print(
        m,
        "generators,",
        len(signs),
        "sign classes,",
        1 << m,
        "coefficients,",
        count,
        "nontrivial tests,",
        steps,
        "pivots, maximum scale",
        maxden,
    )


if __name__ == "__main__":
    check(10)
