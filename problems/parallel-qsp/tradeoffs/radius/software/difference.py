"""Independent exact rational tests for the matrix and endpoint inequalities."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod
from random import Random

from peaks import bracket


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def node(z, v):
    """Bound the maximum modulus in each gap using exact slope bisection."""
    h = [(Q(-1), Q(-1))]
    m = len(z)
    for j in range(1, m):
        l, r = z[j - 1], z[j]
        for _ in range(52):
            x = (l + r) / 2
            d = sum(w / (x - y) for w, y in zip(v, z, strict=True))
            if d < 0:
                r = x
            elif d > 0:
                l = x
            else:
                l = r = x
                break
        need(z[j - 1] < l <= r < z[j], "bad bracket")
        h.append((l, r))
    h.append((Q(1), Q(1)))
    g = []
    for a, b in h:
        x = (a + b) / 2
        low = prod(abs(x - y) ** w for w, y in zip(v, z, strict=True))
        high = prod(max(abs(a - y), abs(b - y)) ** w for w, y in zip(v, z, strict=True))
        need(0 < low <= high, "peak sign")
        g.append((low, high))
    return g


def quotient(a, b):
    return (a[0] / b[1], a[1] / b[0])


def differences(g):
    return [quotient(a, b) for a, b in zip(g[1:], g[:-1], strict=True)]


def ratio(v, z):
    """The exponential of each transformed site coordinate."""
    return [((1 + x) / (1 - x)) ** w for x, w in zip(z, v, strict=True)]


def err(d1, d2):
    """Lower bound for exp(sum of the absolute adjacent-height changes)."""
    return prod(max(a[0] / b[1], b[0] / a[1], Q(1)) for a, b in zip(d1, d2, strict=True))


def sample(rng, m):
    return sorted(Q(s, 50) for s in rng.sample(range(-49, 50), m))


def main():
    random = Random(614759)
    comparisons = 0
    # Mixed-sign changes avoid equality from telescoping all the differences.
    for m in range(2, 7):
        for _ in range(12):
            z = sample(random, m)
            z2 = sample(random, m)
            while (
                not min(a - b for a, b in zip(z, z2, strict=True))
                < 0
                < max(a - b for a, b in zip(z, z2, strict=True))
            ):
                z2 = sample(random, m)
            v = [random.randrange(1, 4) for i in range(m)]
            d = err(differences(node(z, v)), differences(node(z2, v)))
            R = prod(max(a / b, b / a) for a, b in zip(ratio(v, z), ratio(v, z2), strict=True))
            need(R <= d, (R, d))
            comparisons += 1
    print("independent contractions", comparisons, flush=True)
    n = 0
    # Against the symmetric three-site equal-peak configuration, use
    # all nonconstant ordered fractions in {0,1/4,1/2,3/4,1}. Compare
    # fourth powers so each test uses rational arithmetic throughout.
    for q in (2, 3, 4, 6, 8, 16):
        a, *_ = bracket(q)
        base = (1 + a) / (1 - a)
        for _ in range(8):
            x = sample(random, 3)
            v = (1, 2 * (q - 1), 1)
            maxheight = max(y[0] for y in node(x, v))
            for t in combinations_with_replacement(range(5), 3):
                if len(set(t)) == 1:
                    continue
                test = prod(
                    ((1 + y) ** k * (1 - y) ** (4 - k)) ** w
                    for y, k, w in zip(x, t, v, strict=True)
                )
                need(test <= base ** (t[-1] - t[0]) * maxheight**4, "comparison")
                n += 1
    print("independent endpoint tests", n)


if __name__ == "__main__":
    main()
