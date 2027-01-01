"""Exact integer checks for count restoration and terminal degree quotas.

The tests vary the counts independently of the analytic construction. They
check that the rounding identities preserve all requested degrees.
"""


def require(value, why):
    if not value:
        raise ArithmeticError(why)


def ceildiv(x, y):
    return -(-x // y)


def leaf_counts(n, k):
    q, r = divmod(n, k)
    return [q + (i < r) for i in range(k)]


def proportional_counts():
    """Test floor targets, including the smallest permitted share."""
    total = 0
    for inv in range(2, 40):
        for m in range(16):
            for u in range(m + 1):
                p = 10000 * inv * (1 + m)
                for s in (2 * p * inv, 2**1024 + inv):
                    n = s + m
                    N = p + m
                    low = ceildiv(n, inv)
                    for h in sorted(set((low, n - low, n // 2))):
                        if min(h, n - h) * inv < n:
                            continue
                        small = h * N // n
                        require(min(small, N - small) * (2 * inv) >= N, "small ratio")
                        u1 = h * u // n
                        for a in (max(0, small - m + u), min(p + u, small)):
                            s1 = a - u1 + h - small
                            require(0 <= s1 <= s, "distant allocation")
                            require(small - a + u1 + s1 == h, "first degree")
                            err = s1 * n - h * s
                            rhs = a * n - h * (p + u) - (u1 * n - h * u)
                            rhs += h * N - small * n
                            require(err == rhs, "discrepancy identity")
                            require(abs(err) <= (p + u + 2) * n, "discrepancy size")
                            total += 1
    return total


def study(k, n, fixed):
    """Test roundings for fixed and growing widths, including odd degrees."""
    nodes = [(k, n)]
    powers = []
    bounds = n // k, ceildiv(n, k)
    leaves = []
    exceptional = 0
    while nodes:
        d, m = nodes.pop()
        require(d * bounds[0] <= m <= d * bounds[1], "node bounds")
        if d & (d - 1) == 0:
            powers.append(d)
            leaves.extend(leaf_counts(m, d))
            continue
        exceptional += 1
        left = 1 << (d.bit_length() - 1)
        if not fixed and 3 * left > 2 * d:
            left //= 2
        degree = ceildiv(left * m, d) if 2 * left < d else left * m // d
        require(0 < left < d and 0 < degree < m, "positive pieces")
        if fixed:
            require(m <= (2 * k) * min(degree, m - degree), "positive ratio")
        else:
            require(d <= 3 * left <= 2 * d, "width fraction")
            require(m <= 3 * degree <= 2 * m, "degree fraction")
        nodes.extend(((left, degree), (d - left, m - degree)))
    require(sum(powers) == k, "total width")
    require(exceptional == len(powers) - 1, "cut count")
    if fixed:
        require(len(powers) == k.bit_count(), "binary powers")
    else:
        require(3**exceptional <= k * 2**exceptional, "single path length")
    require(sorted(leaves, reverse=True) == leaf_counts(n, k), "terminal degrees")


def trees():
    total = 0
    for k in (*range(2, 98), 127, 128, 129, 511, 512, 513, 4097):
        degrees = range(k, 2 * k) if k < 100 else (k, 2 * k - 1, 17 * k + k // 2)
        for n in (*degrees, 2**1024 + k - 1):
            for fixed in (False, True):
                study(k, n, fixed)
                total += 1
    return total


if __name__ == "__main__":
    print("Proportional restorations", proportional_counts())
    print("Fixed and growing width trees", trees())
