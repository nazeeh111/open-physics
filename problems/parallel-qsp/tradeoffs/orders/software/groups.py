"""Check the simultaneous multi-group comparison by direct finite maximization."""
from fractions import Fraction as Q
from random import Random

from words import delays, partitions, require


def cycle(rows):
    b = len(rows[0])
    return sum(max(row[a] - row[(a + 1) % b] for row in rows) for a in range(b))


def check(rows, widths, group):
    d = sum(widths)
    sizes = [group.count(c) for c in range(max(group) + 1)]
    j0 = sizes.index(max(sizes))
    r = d - sizes[j0]
    require(0 < r < d)
    h = Q(d * d - sum(p * p for p in sizes), 2 * d)
    require(Q(r, 2) <= h <= r)
    # Maximize each centered group sum independently.
    scores = [[d * sum(y for y, j in zip(row, group) if j == c) - p * sum(row)
               for row in rows] for c, p in enumerate(sizes)]
    tests = [seq.index(max(seq)) for seq in scores]
    y = tests[j0]
    lhs = Q(sum(max(seq) for seq in scores), d)
    cost = local = resid = linear = pair = 0
    pos = ell = mass = 0
    for b in widths:
        work = [row[pos:pos + b] for row in rows]
        word = group[pos:pos + b]
        pos += b
        w = [word.count(c) for c in range(len(sizes))]
        if w[j0] != b:
            ell += 1
            mass += b
        sum_d = Q(sum(delays(word)), b)
        pair_d = Q(b * b - sum(p * p for p in w), 2 * b)
        require(sum_d <= pair_d)
        pair += pair_d
        cost += cycle(work) * sum_d
        e = [sum(part) - Q(b, d) * sum(row) for row, part in zip(rows, work)]
        for j, p in enumerate(w):
            t = tests[j]
            local += sum(v for a, v in enumerate(work[t]) if word[a] == j)
            local -= Q(p, b) * sum(work[t])
            resid += Q(p, b) * (e[t] - e[y])
            if j != j0:
                linear += Q(p, b) * (max(e) - min(e))
    require(pos == d and pair <= h)
    require(local <= cost and resid <= linear and lhs == local + resid)
    g = len(widths)
    require(1 <= ell <= min(g, r))
    require(Q(r, d) <= Q(mass, d) <= min(1, Q(2 * ell, g)))
    require(g * r <= 2 * d * ell)


def run():
    rng = Random(15351)
    tests = sharp = 0
    for d in range(2, 9):
        # Prefix columns attain the summed deficits for all set partitions.
        model = [[t - d * int(i < t) for i in range(d)] for t in range(d)]
        require(cycle(model) == d)
        rows = [[rng.randrange(-31, 32) for i in range(d)] for _ in range(5)]
        widths = ([2] * (d // 2 - 1)) + [2 + d % 2]
        for group in partitions(d):
            for c, a in enumerate(delays(group)):
                require(max(sum(v for v, j in zip(row, group) if j == c)
                            for row in model) == a)
            if group == tuple(sorted(group)):
                num = d * d - sum(group.count(c) ** 2 for c in set(group))
                require(2 * sum(delays(group)) == num)
                sharp += 1
            check(rows, widths, group)
            tests += 1
    print(tests, "nontrivial partitions and", sharp, "consecutive extremizers")
    for i in range(260):
        b = rng.randrange(2, 8)
        widths = [rng.randrange(b, 2 * b) for _ in range(rng.randrange(2, 9))]
        d, k = sum(widths), rng.randrange(2, min(9, sum(widths)) + 1)
        group = list(range(k)) + [rng.randrange(k) for a in range(d - k)]
        rng.shuffle(group)
        rows = [[rng.randrange(-10**45, 10**45) for a in range(d)] for _ in range(7)]
        check(rows, widths, group)
    print("260 additional tests with unequal widths and signed integer fields")


if __name__ == "__main__":
    run()
