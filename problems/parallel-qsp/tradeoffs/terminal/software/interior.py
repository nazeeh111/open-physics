"""Exact finite controls for the moving-contact and profile arguments."""

from fractions import Fraction as Q
from math import comb
from random import Random


def require(flag, why):
    if not flag:
        raise ArithmeticError(why)


def powers(y, count):
    """Real parts of integer powers of an exact rational complex number."""
    a, b = y
    u, v = 1, 0
    out = [u]
    for _ in range(count):
        u, v = a * u - b * v, b * u + a * v
        out.append(u)
    return out


def pair_law():
    # R_*(x) = product of squared distances to the two given roots.
    # The dual-law contrast vanishes on this support.
    for i in range(257):
        x = Q(i, 256)
        distances = [(x - a) ** 2 + Q(1, 64) for a in (Q(1, 8), Q(7, 8))]
        loss = Q(25, 1024) - distances[0] * distances[1]
        require(loss == x * (1 - x) * (x - Q(1, 2)) ** 2, "paired identity")
        require((loss == 0) == (i in (0, 128, 256)), "paired maxima")
    for a in [Q(1, 8), Q(7, 8)]:
        d0, d1 = a**2 + Q(1, 64), (1 - a) ** 2 + Q(1, 64)
        dh = (a - Q(1, 2)) ** 2 + Q(1, 64)
        require(dh**2 == d0 * d1, "exact dual identity")
    print("257 dyadic probes, three paired maxima and two exact dual identities")


def hasse(coeffs, center, shift):
    return sum(
        comb(j, shift) * coeffs[j] * center ** (j - shift)
        for j in range(shift, len(coeffs))
    )


def moving():
    checked = 0
    for l in range(3, 31):
        d = Q(1, 2**l)
        c = [2, -(d**2), d**2 + 2 * d, -2 * d - 1, 1]
        for x in [Q(i, 32) for i in range(-32, 65)] + [d]:
            y = hasse(c, x, 0)
            require(y == 2 + x * (x - d) ** 2 * (x - 1), "drift polynomial")
            require(y >= 1, "positivity")
            if 0 <= x <= 1:
                require(y <= 2 and (y == 2) == (x in (0, d, 1)), "drift contacts")
            checked += 1
        # Newton recurrence for the inverse sums over all four roots.
        # The first coefficient tends to zero, the third stays separated.
        coeff = [hasse(c, 0, j) / Q(c[0]) for j in range(5)]
        p = [0]
        for j in range(1, 4):
            z = -j * coeff[j] - sum(p[h] * coeff[j - h] for h in range(1, j))
            p.append(z)
        require(p[1] == d**2 / 2 and p[3] >= 1, "vanishing slope, stable cubic")
        require(hasse(c, 1, 1) == (1 - d) ** 2, "stable opposite slope")
    print(f"{checked} exact moving-root values and 28 Newton moment checks")


def envelope():
    trials = 0
    modular = 0
    for width in range(13, 185):
        h = width // 13
        head = list(range((width + 3) // 4, width // 3 + 1))
        lower = (3 * width + 3) // 4
        require(len(head) >= h and lower + h - 1 <= 7 * width // 8, "label ranges")
        for c in range(width):
            # All terms have common denominator 16w. Taking the larger
            # of beta and a vertex, then the indicated 1/16 inflation.
            total = sum(
                max(
                    8 * (j - 1) + width * int(lower <= j < lower + h),
                    16 * (c - width * int(j <= c)),
                )
                for j in range(1, width + 1)
            )
            require(3 * total <= 16 * width**2, "inflated ceiling")
            for j in head:
                loss = (j - 1) - (c - width * int(j <= c))
                require(loss == (j - 1 - c) % width, "modular identity")
                modular += 1
            trials += 1
    # The closest risky outer vertex is at 3/4. This is the margin
    # after retaining a fixed increase in the tail allowance.
    require(Q(1, 192) - Q(1, 208) == Q(1, 2496), "inflation margin")
    print(f"{trials} inflated vertices and {modular} modular deficits")


def exterior():
    rng = Random(90381)
    n = 7000
    for _ in range(n):
        a, b = Q(rng.randrange(-31, 32), 128), Q(rng.randrange(-31, 32), 128)
        delta, omega = Q(rng.randrange(-9, 10), 16), Q(rng.randrange(-9, 10), 16)
        p = powers((a, b), 4)
        absolute = (a * a + b * b) * ((delta + omega * a) ** 2 + (omega * b) ** 2)
        realpart = delta * p[1] + omega * p[2]
        real_square = delta**2 * p[2] + 2 * delta * omega * p[3] + omega**2 * p[4]
        require(2 * realpart**2 - real_square == absolute, "quadratic identity")
        require(p[4] == (a * a + b * b) ** 2 - 8 * a * a * b * b, "real fourth power")
        require(absolute >= omega**2 * b * b * (a * a + b * b), "angular control")

        # At any point of a real test, check the split of the loss and
        # the reciprocal smoothness of the normalizing weight.
        x = Q(rng.randrange(0, 129), 128)
        u, v = 70 * a, 70 * b
        sq = max(u * u + v * v, (1 - u) ** 2 + v * v)
        excess = sq - (x - u) ** 2 - v * v
        exact = x * (1 - x) + (
            (1 - x) * (1 - 2 * u) if u <= Q(1, 2) else x * (2 * u - 1)
        )
        require(excess == exact, "chord identity")
        require(excess >= x * (1 - x) * (1 + abs(1 - 2 * u)), "directional weight")
    # A field with the first three signed moments canceled can have
    # only fourth-order detection. The newest identity separates it.
    diag = [powers((Q(x, 64), Q(y, 64)), 4) for x in (-1, 1) for y in (-1, 1)]
    require(
        [sum(p[j] for p in diag) for j in range(1, 5)] == [0, 0, 0, Q(-16, 64**4)],
        "diagonal cancellation",
    )
    print(f"{n} quadratic, fourth-order, chord and direction checks")
    print("Four-diagonal cancellation distinguished at order four")


if __name__ == "__main__":
    pair_law()
    moving()
    envelope()
    exterior()
