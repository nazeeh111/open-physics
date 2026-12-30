"""Exact finite endpoint slopes."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from first import jet
from threshold import require


def invert(rows):
    """Rational inverse. The proof ensures the selected rows are independent."""
    r = len(rows)
    a = [list(map(Q, row)) + [Q(int(i == j)) for j in range(r)]
         for i, row in enumerate(rows)]
    for i in range(r):
        p = next(j for j in range(i, r) if a[j][i])
        a[i], a[p] = a[p], a[i]
        a[i] = [u / a[i][i] for u in a[i]]
        for j in range(r):
            if j != i and a[j][i]:
                a[j] = [u - a[j][i]*v for u, v in zip(a[j], a[i])]
    return [row[r:] for row in a]


def slope(k, s):
    """Return D, a minimizing q, coefficient annihilator and zero positions."""
    require(type(k) is int and 1 <= k <= 64, "use 1 to 64 base slots")
    require(type(s) is int and 0 <= s <= 5, "use 0 to 5 spare slots")
    require(comb(k+s, s) <= 30000, "too many row choices")
    h = jet(k) + [0] * s
    r = range(k+s+1)
    c = [i * h[i] + (i-1) * h[i-1] for i in r]
    a = [[c[i-j] if i >= j else 0 for j in range(s)] for i in r]
    for ids in combinations(range(1, k+s+1), s):
        inv = invert([a[i] for i in ids])
        q = [-sum(t * h[i] for t, i in zip(row, ids)) for row in inv]
        v = [x + sum(t*y for t, y in zip(q, row)) for x, row in zip(h, a)]
        require(tuple(j for j, w in enumerate(v) if not w) == ids, "zero pattern")
        psi = [Q((w > 0) - (w < 0)) for w in v]
        u = [-sum(a[i][j] * psi[i] for i in r) for j in range(s)]
        for j, i in enumerate(ids):
            psi[i] = sum(row[j] * b for row, b in zip(inv, u))
        if max(map(abs, psi)) > 1:
            continue
        length = sum(map(abs, v))
        require(sum(x*y for x, y in zip(h, psi)) == length, "endpoint dual gap")
        require(all(sum(a[i][j] * psi[i] for i in r) == 0 for j in range(s)),
                "annihilator")
        return length - 1 + (-1)**k, q, psi, ids
    raise ValueError("no exact vertex")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("spares", type=int)
    opt = parser.parse_args()
    d, q, dual, ids = slope(opt.k, opt.spares)
    print("Derivative in 1/2 minus error", d)
    print("Coefficients of q", *q)
    print("Annihilating functional", *dual)
    print("Vanishing coefficients", *ids)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
