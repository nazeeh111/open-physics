"""Exact controls for count profiles, the vertex bound and zero-sum rounding."""

from fractions import Fraction as Q
from random import Random


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def exponents():
    regular = jumps = 0
    for b in (16, 32, 64, 128, 256, 512):
        q = 1 << b
        for k in (2, 3, 7, 1 << (b // 2), q):
            for rem in (0, k - 1):
                n = k * q + rem
                for a2 in (0, 1, 2, 4, 8, 16):
                    for s8 in range(1, 16):
                        depth = b * a2 * s8 // 16
                        h = 1 << (depth + 1)
                        # Count midpoints at either end for the symmetric
                        # law with mass r**(a2/2)/2 within radius r.
                        left = (2 * n + h) // (2 * h)
                        # At exponent zero all mass is at the two endpoints.
                        # The generalized inverse sends a tied median to -1.
                        right = left if a2 else n - left
                        for count in (left, right):
                            value = n + q * count
                            target = n << max(0, b - depth)
                            require(target <= 2 * value and value <= 3 * target)
                            regular += 1
            for j8 in range(1, 8):
                roots = 1 << (b * (8 - j8) // 8)
                for s8 in range(1, 16):
                    full = roots if s8 <= 8 else roots >> (b * (s8 - 8) // 8)
                    for extra in (0, k // 2):
                        count = k * full + (extra if s8 <= 8 else 0)
                        estimate = k + count
                        predicted = k << max(0, b * (8 - j8 - max(0, s8 - 8)) // 8)
                        require(predicted <= estimate <= 3 * predicted)
                        jumps += 1
    print("Endpoint profiles: regular law tests", regular, "initial jump tests", jumps)


def rounding():
    rng = Random(1171639)
    vertices = totals = 0
    for k in range(2, 65):
        c = (2 * (k - 1) + 2) // 3
        kb = Q(c * (c - 1) + 4 * c * (k - c), 4 * k)
        h = Q(k * k // 4, k)
        require(h <= kb)
        for ell in range(k):
            v = [Q(ell, k) - int(i < ell) for i in range(k)]
            require(sum(max(z, Q(i, 2 * k)) for i, z in enumerate(v)) <= kb)
            for d in range(k):
                require(abs(ell - d) * (k - abs(ell - d)) <= k * h)
            vertices += k
        for _ in range(40):
            u = [rng.randrange(-500, 501) for i in range(k - 1)]
            u.append(-sum(u))
            gap = rng.randrange(1, 501)
            floors = [a // gap for a in u]
            need = -sum(floors)
            for i in sorted(range(k), key=lambda j: -(u[j] % gap))[:need]:
                floors[i] += 1
            r = [a - b * gap for a, b in zip(u, floors)]
            require(sum(floors) == sum(r) == 0)
            require(max(abs(z) for z in r) <= gap)
            require(sum(max(0, z) for z in r) <= gap * h)
            totals += 1
    print("Exact vertex comparisons", vertices, "roundings", totals)


def asymmetric():
    """Test the signed-quantile identity with atoms and an uneven split."""
    rng = Random(179)
    trials = 0
    for k in range(2, 30):
        for b in (2, 5, 13):
            for r in sorted({0, 1, k // 2, k - 1}):
                theta = Q(r, k)
                excess = Q()
                for right in (False, True):
                    n = k * b + (0 if right else r)
                    # The reflected quantile is increasing in either case.
                    row = sorted(
                        Q(rng.randrange(1, 13), 12) * (-1 if right else 1)
                        for _ in range(n)
                    )
                    mean = sum(row) / n
                    whole, rem = divmod(n * r, k)
                    center = row[whole]
                    integral = (sum(row[:whole]) + Q(rem, k) * row[whole]) / n
                    spread = theta * mean - integral
                    deviation = sum(abs(v - center) for v in row) / n
                    require((2 * theta - 1) * (mean - center) + deviation == 2 * spread)
                    require(0 <= spread <= theta * (1 - theta))
                    excess += spread
                    cutoff = r * (b + int(not right))
                    for batch, width, predicted in [
                        (row[:cutoff], r, integral / theta if r else Q()),
                        (row[cutoff:], k - r, (mean - integral) / (1 - theta)),
                    ]:
                        if not width:
                            continue
                        require(len(batch) % width == 0)
                        targets = [batch[j::width] for j in range(width)]
                        means = [sum(g) / len(g) for g in targets]
                        require(max(means) - min(means) <= Q(1, b))
                        require(max(abs(m - predicted) for m in means) <= Q(2, b))
                require(0 <= excess <= 2 * theta * (1 - theta))
                if r:
                    for B in (-10, -1, 0, 1, 10):
                        # Check both possible signs of the ideal contrasts.
                        x, L = Q(9, 10), 4
                        d1 = B + (1 - theta) * L - x * excess / theta
                        d0 = B - theta * L + x * excess / (1 - theta)
                        left = theta * abs(d1) + (1 - theta) * abs(d0)
                        right = max(
                            abs(B),
                            2 * theta * (1 - theta) * L
                            + (2 * theta - 1) * B
                            - 2 * x * excess,
                        )
                        require(left == right)
                trials += 1
    print("Asymmetric quantile and cyclic assignment tests", trials)


if __name__ == "__main__":
    exponents()
    rounding()
    asymmetric()
