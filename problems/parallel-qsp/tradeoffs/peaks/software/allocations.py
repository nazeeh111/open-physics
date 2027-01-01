"""Exact examples of the finite lemma, ordered cuts and the two-site optimizer."""

from fractions import Fraction as F

from certify import check


def h(k):
    return F((k * k) // 4, k)


def vertex(k, c):
    return [F(c, k) - int(j < c) for j in range(k)]


def mean(rows, p):
    return [sum(w * value for w, value in zip(p, col)) for col in zip(*rows)]


def round_zero(y):
    check(sum(y) == 0, "zero sum before rounding")
    k = len(y)
    base = [x // 1 for x in y]
    frac = [x - f for x, f in zip(y, base)]
    up = -sum(base)
    check(up == sum(frac) and 0 <= up < k, "fractional sum")
    for j in sorted(range(k), key=lambda j: -frac[j])[:up]:
        base[j] += 1
    residual = sum(max(x - d, 0) for x, d in zip(y, base))
    check(sum(base) == 0 and residual <= F(up * (k - up), k) <= h(k),
          "integer correction")
    return base


def test_matrix(k, seed):
    cap = h(k)
    rows, steps = [], []
    prices = [None, F(0), F(1, 3), F(1, 2), F(1), F(2, 7)]
    for i in range(5):
        step = prices[((i + 1) * seed + i) % len(prices)] if seed % 9 else None
        steps.append(step)
        if step is None:
            rows.append(vertex(k, (seed + 3 * i) % k))
        else:
            block = [F(((seed + j) * (i + 2)) % 29 - 14, 7) for j in range(k)]
            total = (1 - step) * cap * F((seed + i) % 6 - 1, 4)
            rows.append([v + (total - sum(block)) / k for v in block])
    # Enlarge negative upper sums to zero as in the finite lemma.
    for r in rows:
        r[0] += max(0, -sum(r))
    sums = list(map(sum, rows))
    a, b = F(seed % 7, 6), F(seed % 11, 10)
    plus = [a, 1 - a, 0, 0, 0]
    minus = [0, 0, b, 1 - b, 0]
    p, n = mean(rows, plus), mean(rows, minus)

    def movable(weights):
        return [i for i, w in enumerate(weights) if w and steps[i] is not None]

    if sum(p) < sum(n) or (sum(p) == sum(n) and not movable(plus)):
        p, n, plus, minus = n, p, minus, plus
    kind = "rigid"
    if movable(plus):
        i = movable(plus)[0]
        delta = (sum(p) - sum(n)) / k
        residual = [x - y - delta for x, y in zip(p, n)]
        if steps[i]:
            kind = "integer"
            factor = plus[i] * steps[i]
            d = round_zero([v / factor for v in residual])
            correction = [steps[i] * v for v in d]
        else:
            kind = "real"
            correction = [v / plus[i] for v in residual]
        rows[i] = [x - y for x, y in zip(rows[i], correction)]
        p = mean(rows, plus)
    else:
        check(not movable(minus), "movable row missed")

    level = [max(x, y) for x, y in zip(p, n)]
    check(sum(level) <= cap, "two averages")
    level[-1] += cap - sum(level)
    final = []
    for i, total in enumerate(sums):
        v = p if plus[i] else n if minus[i] else None
        if v is None:
            final.append([x - (cap - total) / k for x in level])
        elif sum(v) == cap:
            final.append(level[:])
        else:
            final.append([x - (cap - total) * (x - y) / (cap - sum(v))
                          for x, y in zip(level, v)])
    check(list(map(sum, final)) == sums, "row sums")
    check(mean(final, plus) == p and mean(final, minus) == n, "column constraint")
    check(sum(map(max, zip(*final))) <= cap, "final cap")
    return kind

def cuts():
    """Track both ends of an interval along paths in the ordered grouping tree."""
    count = 0
    for k in (8, 19, 48, 137, 1025, 10**12 + 17, 2**151 + 99):
        for b in (2, 3, 6, 9):
            if b > k:
                continue
            for q in (1, 37, 2**75):
                for extra in (0, 1, k // 2, k - 1):
                    n = k * q + extra
                    groups = (k + b - 1) // b

                    def prefix(group):
                        labels = min(group * b, k)
                        return q * labels + min(labels, extra)

                    for leaf in {0, k // b - 1, k // (2 * b)}:
                        for first, last in ((0, 1), (1, n - 1),
                                            (n // 4, n // 3),
                                            (n // 3, 9 * n // 10)):
                            low, high = 0, groups
                            left, right = first, last
                            while high - low > 1:
                                mid = (low + high) // 2
                                total = prefix(high) - prefix(low)
                                part = prefix(mid) - prefix(low)
                                a, z = left * part // total, right * part // total
                                check(abs((z - a) * total - (right - left) * part)
                                      < total, "single interval cut")
                                if leaf < mid:
                                    left, right, high = a, z, mid
                                else:
                                    left, right, low = left - a, right - z, mid
                            d = prefix(high) - prefix(low)
                            check(low == leaf and b * q <= d <= b * (q + 1), "leaf")
                            check(abs(n * (right - left) - d * (last - first)) <= 5 * n,
                                  "accumulated interval discrepancy")
                            count += 1
    return count


def lower(n, k):
    """Entries record minimum omitted degree and number of feasible assignments."""
    q, extra = divmod(n, k)
    r = k // 2
    sizes = [q + int(i < extra) for i in range(k)]
    state = {0: (0, 1)}
    for size in sizes:
        new = {}
        for used, (cost, ways) in state.items():
            for markers in range(min(size, r - used) + 1):
                target = used + markers
                value = cost + (0 if markers else size)
                old, number = new.get(target, (n + 1, 0))
                new[target] = min(old, value), number + ways
        state = new
    d, ways = state[r]
    check(d == (k - r) * q + max(extra - r, 0), "optimal omitted degree")
    exponent = F(n - r, r)
    check(exponent >= q and F(d) / exponent >= h(k) and exponent + 1 >= 2 * q,
          "lower power")
    return ways


def main():
    tally = {"rigid": 0, "integer": 0, "real": 0}
    for k in range(2, 12):
        for seed in range(99):
            tally[test_matrix(k, seed)] += 1
    print("exact two-average checks", tally)
    print("ordered-cut paths", cuts())
    lists = ways = 0
    for k in range(2, 24):
        for q in (1, 2, 3, 7, 31):
            for residue in range(k):
                lists += 1
                ways += lower(k * q + residue, k)
    print("two-site instances", lists, "marker assignments", ways)
    for q in range(1, 101):
        costs = [q] + [0] * q
        check(all(c >= q * (1 - j) for j, c in enumerate(costs)), "tuple support")
        check(F(costs[0] + costs[1], 2 * (2 * q - 1)) == F(q, 4 * q - 2),
              "fractional value")
    print("fractional certificates", 100)


if __name__ == "__main__":
    main()
