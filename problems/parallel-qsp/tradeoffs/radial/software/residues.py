"""Finite exact controls of the endpoint residue formulas. Standard library."""

from collections import Counter
from fractions import Fraction as Q
from random import Random


def require(condition, *values):
    if not condition:
        raise ArithmeticError(values)


counts = Counter()


def envelope():
    for k in range(2, 129):
        best = -1
        for c in range(k):
            # Scale G_k by 4 k^2 and vector entries by 2 k.
            u = [2 * c - 2 * k * (j <= c) for j in range(1, k + 1)]
            require(sum(u) == 0)
            value = 2 * sum(max(0, v - j) for j, v in enumerate(u))
            if 2 * c <= k:
                require(value == c * (c + 1))
                nominal = c * c
            else:
                require(value == (k - c) * (3 * c - k + 1))
                nominal = (k - c) * (3 * c - k)
            require(0 <= value - nominal <= k and 3 * nominal <= k * k)
            require(4 * (k * k // 4) - k * (k - 1) <= k)
            best = max(best, value)
            counts["envelope"] += 1
        leading = (2 * (k - 1) + 2) // 3
        require(
            best == leading * (leading - 1) + 4 * leading * (k - leading) - k * (k - 1)
        )
        require(best >= 4 * (k * k // 4) - k * (k - 1))
        # Conditional law uniform on residues 0,...,m-1.
        for m in range(1, k + 1):
            for j in range(1, k + 1):
                mean_scaled = m * (m - 1) - 2 * k * max(0, m - j)
                require(mean_scaled <= m * (j - 1))
                counts["truncated-uniform labels"] += 1


def radial():
    rng = Random(778021)
    for k in range(2, 16):
        for c in range(k):
            # Real occurrences at 1 +/- 2^{-depth}, including repeated roots.
            for length in (1, k, 3 * k + 1, 20 * k + 3):
                depth = sorted(
                    (rng.randrange(2, 59) for _ in range(length)), reverse=True
                )
                arms = [1 if i % k == 0 else -1 for i in range(length)]
                roots = [1 + a * Q(1, 1 << h) for a, h in zip(arms, depth)]
                assigned = [(c + i) % k for i in range(length)]
                v0 = [c - k * (j < c) for j in range(k)]
                # Compare to the integral of the negative discrepancy
                # on [1,60] in log base two units, times k.
                expected = [59 * t for t in v0]
                for root, j in zip(roots, assigned):
                    h = abs(root - 1).denominator.bit_length() - 1
                    for l in range(k):
                        expected[l] += (h - 1) * (1 - k * (j == l))
                # Sweep rational shells by their integer depth.
                # Count all equal sites before moving a boundary.
                multiplicity = Counter(
                    abs(t - 1).denominator.bit_length() - 1 for t in roots
                )
                direct = [0] * k
                deeper = c
                for h in range(59, 0, -1):
                    deep = deeper % k
                    for j in range(k):
                        direct[j] += deep - k * (j < deep)
                    deeper += multiplicity[h]
                require(expected == direct, (k, c, length, expected, direct))
                counts["exact radial sweeps"] += 1


def groups():
    rng = Random(875727)
    # Propagate interval endpoints through actual prefix cuts, including remainders.
    for q in (2, 3, 17, 1 << 120):
        for k in (2, 3, 8, 27, 99, 503, 1 << 198):
            for rem in {0, 1, k // 2, k - 1}:
                n = k * q + rem
                for l in (2, 3, 9, 17):
                    if l > k:
                        continue
                    for _ in range(10):
                        lo = rng.randrange(n + 1)
                        hi = rng.randrange(lo, n + 1)
                        left, right = 0, (k + l - 1) // l
                        x, y = lo, hi
                        index = rng.randrange(k // l)

                        def degree(j, l=l, k=k, n=n):
                            return min(j * l, k) * n // k

                        while right - left >= 2:
                            mid = (left + right) // 2
                            a = degree(mid) - degree(left)
                            d = degree(right) - degree(left)
                            if index < mid:
                                x, y = x * a // d, y * a // d
                                right = mid
                            else:
                                x, y = x - x * a // d, y - y * a // d
                                left = mid
                            counts["prefix cuts"] += 1
                        require(left == index)
                        D = degree(right) - degree(left)
                        require(abs(D * k - n * l) <= k)
                        require(abs(n * (y - x) - D * (hi - lo)) <= 5 * n)
                        require(abs(k * (y - x) - l * (hi - lo)) <= 6 * k)
                        counts["group counts"] += 1


def overlap():
    for k in range(2, 65):
        for a in range(k):
            for b in range(k):
                n = abs(a - b)
                # L1 distance times k^2 in the piecewise-constant label variable.
                direct = sum(abs(a - k * (j < a) - b + k * (j < b)) for j in range(k))
                require(direct == 2 * n * (k - n))
                counts["periodic comparisons"] += 1


def set_functionals():
    # Dyadic cells of equal lengths. Maximizing over a length budget
    # reduces to sorting, and partial cells give linear interpolation.
    rng = Random(41938)
    for k in range(2, 100):
        for _ in range(40):
            p = rng.randint(1, 40)
            r = rng.randrange(p + 1)
            values = []
            for _ in range(p):
                c = rng.randrange(k)
                values.append(c * (c + 1) if 2 * c <= k else (k - c) * (3 * c - k + 1))
            values.sort(reverse=True)
            d = 4 * (k * k // 4) - k * (k - 1)
            original = max(i * d + sum(values[: r - i]) for i in range(r + 1))
            clipped = r * d + sum(max(v - d, 0) for v in values[:r])
            require(original == clipped)
            counts["length optimizations"] += 1


if __name__ == "__main__":
    envelope()
    radial()
    groups()
    overlap()
    set_functionals()
    for key, value in sorted(counts.items()):
        print(key, value)
