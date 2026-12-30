"""Finite comparison stress test. Enumerate all small shapes exactly.
No production imports. Characters are calculated using the beta-number
hook removal rule. Skew tableau counts use paths on Young's lattice.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb


def need(t, msg):
    if not t:
        raise ArithmeticError(msg)


@lru_cache(None)
def partition(n, maxrow):
    if n == 0:
        return ((),)
    return tuple((i,) + p for i in range(min(n, maxrow), 0, -1) for p in partition(n - i, i))


@lru_cache(None)
def count(lam, mu=()):
    if any(i >= len(lam) or a > lam[i] for i, a in enumerate(mu)):
        return 0
    if sum(lam) == sum(mu):
        return 1
    return sum(
        count(lam[:i] + ((a - 1,) if a > 1 else ()) + lam[i + 1 :], mu)
        for i, a in enumerate(lam)
        if i == len(lam) - 1 or a > lam[i + 1]
    )


@lru_cache(None)
def chi(lam, ell):
    # Rim-hook removal via a single bead moved down by ell.
    h = len(lam)
    b = [x + h - i - 1 for i, x in enumerate(lam)]
    ans = 0
    for i, a in enumerate(b):
        if a < ell or a - ell in b:
            continue
        z = b[:]
        z[i] -= ell
        z.sort(reverse=True)
        mu = tuple(x - h + i + 1 for i, x in enumerate(z) if x > h - i - 1)
        need(sum(mu) == sum(lam) - ell, (lam, ell, mu))
        ans += (-1) ** (z.index(a - ell) - i) * count(mu)
    return ans


def strip(lam, nu):
    if not len(nu) <= len(lam) <= len(nu) + 1:
        return False
    return all(lam[i] >= v >= (lam[i + 1] if i + 1 < len(lam) else 0) for i, v in enumerate(nu))


@lru_cache(None)
def weight(lam):
    n = sum(lam)
    beta = lam[1:]
    j = sum(beta)
    w = []
    for i in range(j + 1):
        d = comb(n, i) - (comb(n, i - 1) if i else 0)
        h = sum((-1) ** t * count(beta, (1,) * t) for t in range(j - i + 1))
        need(h >= 0, (lam, i, h))
        w.append(d * h)
    need(sum(w) == count(lam), (lam, w))
    return w


def main():
    instances = shapes = characters = marginals = mixed = column_gap = 0
    for n in range(1, 17):
        for r in range(n // 2 + 1):
            for nu in partition(r, r):
                instances += 1
                margin = [0] * (r + 1)
                total = 0
                for lam in partition(n, n):
                    if not strip(lam, nu):
                        continue
                    shapes += 1
                    total += count(lam)
                    w = weight(lam)
                    j = len(w) - 1
                    need(j <= r, (n, nu, lam))
                    for i, x in enumerate(w):
                        margin[i] += x
                    for ell in range(r + 1, n + 1):
                        mix = 0
                        for i, x in enumerate(w):
                            t = (n - i, i) if i else (n,)
                            mix += F(x * chi(t, ell), count(t))
                        need(mix == chi(lam, ell), (n, r, lam, ell, mix))
                        characters += 1
                    if len(nu) <= 1:
                        need(sum(w[:-1]) == 0, (nu, lam, w))
                    if sum(bool(x) for x in w) > 1:
                        mixed += 1
                    if r == 4 and j == 4:
                        need(lam[1:] == nu, (lam, nu))
                        need(w[4] == (comb(n, 4) - comb(n, 3)) * count(nu), (nu, w))
                        need(w[2] == (comb(n, 2) - comb(n, 1)) * count(nu, (1, 1)), (nu, w))
                        column_gap += 1
                need(total == comb(n, r) * count(nu), (n, r, nu, total))
                for i, g in enumerate(margin):
                    need(
                        g == (comb(n, i) - (comb(n, i - 1) if i else 0)) * count(nu),
                        (n, r, nu, i, g),
                    )
                    marginals += 1
    print("n=1,...,16, including the optional r=n/2 boundary.")
    print(
        "Fixed input shapes",
        instances,
        "horizontal extensions",
        shapes,
        "normalized cycle identities",
        characters,
    )
    print(
        "Kernel marginals",
        marginals,
        "nontrivial mixtures",
        mixed,
        "r=4 gap shape pairs",
        column_gap,
    )
    # If ell=r, the joint law already fails to have the same means.
    n, r, ell = 5, 2, 2

    def mean(nu):
        return F(
            sum(chi(l, ell) for l in partition(n, n) if strip(l, nu)), comb(n, r) * count(nu)
        )

    x, y = mean((2,)), mean((1, 1))
    need(x == F(2, 5) and y == F(1, 5), (x, y))
    print("ell=r=2, n=5. Conditional means for the pure and column components are", x, y)
    # At r>n/2 the support comparison can fail for ell>r.
    need(chi((1,) * 4, 4) == -1 and F(chi((3, 1), 4), count((3, 1))) == F(-1, 3), "r=3")
    print("r=3, n=4, ell=4. Column score -1, minimum binary score -1/3.")


if __name__ == "__main__":
    main()
