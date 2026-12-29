"""Recheck thresholds and optima of the two-slot coalescence example.

Run python3 -BSO collision_check.py with move_norm.py alongside.
Use --discover to reconstruct the witnesses from the inputs.
All optimization decisions use rational bounds on the continuous norms.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache

from move_norm import Shape, need


class Instance(Shape):
    """Two slots, r=1, u=2**(-j), p=2**(15+3*j), so p*u**3 = 32768."""

    def __init__(self, j):
        need(j >= 4)
        self.j = j
        self.p = 1 << (15 + 3 * j)
        u = Q(1, 1 << j)
        xi = 1 / (Q(5, 2) - 5 * u / 4 + 5 * u * u / 16 - u**3 / 32)
        super().__init__(u - xi, xi * (1 - u / 2 - xi), u, self.p.bit_length() + j + 104)
        self.product = (4 * self.p, 2 * self.p + 1, 1, 2)
        self.full = self.norm(self.product)
        self.cache = lru_cache(maxsize=4096)(self.objective)

    def objective(self, b, d):
        p = self.p
        row = (2 * p + d, p + 1 - b - d, 1, b)
        other = tuple(u - v for u, v in zip(self.product, row, strict=True))
        need(min(row) >= 0 and min(other) >= 0 and sum(row) == sum(other) == 3 * p + 2)
        l, h = self.norm(row)
        ll, hh = self.norm(other)
        return l + ll - self.full[1], h + hh - self.full[0]

    def meets(self, d):
        lo, hi = self.cache(1, d)
        l, h = self.log(Q(3))
        if hi < 2 * l:
            return True
        need(lo > 2 * h, "undecided comparison with 3")
        return False

    def find_threshold(self):
        """For N=32768 a first bracket is enough, proven by the endpoint checks."""
        l = 0
        r = 4 << self.j
        need(not self.meets(l) and self.meets(r), "threshold bracket")
        while r > l + 1:
            m = (r + l) // 2
            if self.meets(m):
                r = m
            else:
                l = m
        return r

    def prove_minimum(self, b, d):
        """Convexity makes two adjacent comparisons sufficient on the entire line."""
        value = self.cache(b, d)
        for child in (d - 1, d + 1):
            if -self.p - b <= child <= self.p + 1 - b:
                need(value[1] < self.cache(b, child)[0], "unresolved neighboring count", b, d)
        return value

    def find_minimum(self, b):
        radius = min(self.p // 2, 20 << self.j)
        lo, hi = -radius, radius
        while lo < hi:
            mid = (lo + hi) // 2
            f = self.cache(b, mid)
            g = self.cache(b, mid + 1)
            if f[1] < g[0]:
                hi = mid
            else:
                need(g[1] < f[0], "unresolved slope", self.j, b, mid)
                lo = mid + 1
        self.prove_minimum(b, lo)
        return lo


# j -> first D with K <= 3 at s=0, then minimizers of the three
# unrestricted lines b=0,1,2. All are checked, including their neighbors.
CASES = {
    4: (53, (122, 63, 0)),
    8: (865, (1973, 1045, 0)),
    16: (221695, (505409, 268127, 0)),
    24: (56754054, (129384898, 68641057, 0)),
    32: (14529038146, (33122534216, 17572111199, 0)),
    48: (952175043979341, (2170718402417586, 1151605879685088, 0)),
    64: (62401743682230119280, (142260201220839005091, 75471642931042051402, 0)),
    128: (
        1151108995459320906344056760929743167105,
        (
            2624237523795240236933114005206402261201,
            1392206081971323335646659933612911888816,
            0,
        ),
    ),
}


def check(j, discover):
    case = Instance(j)
    d, entries = CASES[j]
    if discover:
        need(case.find_threshold() == d, "threshold mismatch")
    need(case.meets(d) and not case.meets(d - 1), "first threshold", j)
    lo, hi = case.cache(2, 0)
    need(hi < 2 * case.log(3)[0], "one B move insufficient")
    print(
        f"j={j}  q={3 * case.p + 2}  first D={d}  one move log K in {case.display((lo, hi))} * 10^-12"
    )
    if discover:
        need(entries == tuple(case.find_minimum(b) for b in range(3)))
    results = [case.prove_minimum(b, t) for b, t in enumerate(entries)]
    best = min(range(3), key=lambda b: results[b][1])
    need(all(i == best or results[i][0] > results[best][1] for i in range(3)))
    print(
        f"  global optimum at b={best}, shift={entries[best]}, log K in {case.display(results[best])} * 10^-12"
    )
    if j == 16:
        need(hi < 2 * case.log(2)[0], "threshold at one B move")
        need(lo > 2 * case.log(Q(199999979, 10**8))[1])
        need(hi < 2 * case.log(Q(199999980, 10**8))[0])
        need(results[0][0] > 2 * case.log(2)[1])
        need(entries[1] > 0)
        for D in (
            0,
            50000,
            100000,
            150000,
            200000,
            d - 1,
            d,
            225000,
            240000,
            250000,
            268127,
            275000,
            300000,
        ):
            # The minimum of a convex function on an interval is obtained
            # by clipping the unrestricted optimum to its endpoints.
            v = case.cache(1, min(D, entries[1]))
            print(f"  D={D} log K(s=0) in {case.display(v)} * 10^-12")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--discover", action="store_true")
    parser.add_argument("--j", type=int, nargs="+", choices=tuple(CASES), default=tuple(CASES))
    args = parser.parse_args()
    for j in args.j:
        check(j, args.discover)


if __name__ == "__main__":
    main()
