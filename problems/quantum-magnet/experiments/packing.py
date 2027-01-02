"""Integer checks of grouped heights and the two-level child sampling bounds.
Run ./run experiments/packing.py to replay. Only --record replaces runs/packing.json.
"""
import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve()
ROOT = HERE.parents[1]


def check(ok, why):
    if not ok:
        raise AssertionError(why)


class Axis:
    """Greedy ramp via counts of arithmetic progressions. Never allocate P entries."""
    def __init__(self, r, M, K, groups, c):
        self.r, self.M, self.K, self.g, self.c = r, M, K, groups, c
        self.P, self.B, self.A = M**K, r**(K+2), r**(K+1)
        self.period = self.P**groups
        self.powers = [M**j for j in range(K)]
        self.native = [r**(2+i) * self.B**h for h in range(groups) for i in range(K)]
        check(self.P - 2 - self.reserved(self.P) >= self.B, "insufficient free digits")

    @cache
    def reserved(self, end):
        """Number of reserved digits strictly below end."""
        return sum((end - f*m + off + self.M*m - 1) // (self.M*m)
                   for m in self.powers for f in (3, 5) for off in (0, 1))

    def prefix(self, a, D):
        if a == 0 or D == 0:
            return 0
        if D == self.P:
            return a*self.B
        free = D - 1 - self.reserved(D)
        return self.c + min(free*self.A, a*self.B-self.r**2)

    def ramp(self, a, h, s):
        """Evaluate by stripping digits from the left, including the right endpoint."""
        if s == self.P**h:
            return a*self.B**h
        v = 0
        while h and a:
            h -= 1
            D, s = divmod(s, self.P**h)
            b = self.prefix(a, D)
            v += b*self.B**h
            a = self.prefix(a, D+1)-b
            check(0 <= a <= self.A, "out-of-range increment")
        return v

    @cache
    def slot(self, D):
        """Locate a ramp by inspecting the lowest nonzero base-M digit."""
        for before in (0, 1):
            x = D + before
            if 0 < x < self.P:
                i = 0
                while x % self.M == 0:
                    x //= self.M
                    i += 1
                if x % self.M in (3, 5):
                    return i, before
        return None

    def axis(self, x):
        v = self.native.copy()
        first = None
        for h in range(self.g):
            top, s = divmod(x, self.P**h)
            hit = self.slot(top % self.P)
            if hit:
                i, before = hit
                j = h*self.K+i
                if first is None:
                    first = j
                f = self.ramp(self.r**(2+i), h, s)
                v[j] = v[j]-f if before else f
        return tuple(v), first


def dense(ax):
    """Small case only. Generate every increment by literal substitution."""
    P, B, A, r = ax.P, ax.B, ax.A, ax.r
    blocked = set()
    for m in ax.powers:
        for f in (3, 5):
            for D in range(f*m, P, ax.M*m):
                check(blocked.isdisjoint((D-1, D)), "overlapping ramps")
                blocked.update((D-1, D))
    words = [[0]*P]
    for a in range(1, A+1):
        row = [0]*P
        row[0], row[-1] = ax.c, r*r-ax.c
        left = a*B-r*r
        for D in range(1, P-1):
            if D not in blocked:
                row[D] = min(left, A)
                left -= row[D]
        check(left == 0, "unallocated increment")
        words.append(row)
    n = 0
    for a in range(A+1):
        word = [a]
        for h in range(ax.g+1):
            direct = list(accumulate(word, initial=0))
            check(direct == [ax.ramp(a, h, s) for s in range(P**h+1)], "ramp mismatch")
            n += len(direct)
            if h < ax.g:
                word = [x for v in word for x in words[v]]
    return n


def minimum(x, y):
    return tuple(map(min, x, y))


def multiply(v, digits):
    return sum(a*b for a, b in zip(v, digits, strict=True))


def reduced():
    axes = [Axis(2, 8, 2, 2, c) for c in (1, 2)]
    values = sum(dense(a) for a in axes)
    profiles = []
    for ax in axes:
        grid = [ax.axis(x)[0] for x in range(ax.period)]
        for x, row in enumerate(grid):
            prev = grid[x-1]
            check(sum(abs(a-b) for a, b in zip(row, prev)) <= ax.A, "unit displacement")
            for j, w in enumerate(row):
                if x % (8**(j+1)) in (3*8**j, 5*8**j):
                    check(w == 0 and prev[j] <= ax.A, "missed seam")
        profiles.append(Counter(grid))
    pairs = Counter()
    for x, nx in profiles[0].items():
        for y, ny in profiles[1].items():
            pairs[minimum(x, y)] += nx*ny
    hist = Counter()
    labels = list(product(range(2), repeat=4))
    for row, copies in pairs.items():
        heights = Counter(multiply(row, v) for v in labels)
        for count in heights.values():
            hist[count] += copies
    area = axes[0].period**2
    check(sum(n*k for k, n in hist.items()) == 16*area and max(hist) == 4, "multiplicity")
    return dict(ramp_values=values, squares=area, distinct_profiles=len(pairs),
                occupied_sites=sum(hist.values()), occupancy_histogram=sorted(hist.items()))


def verify_column(ax, x, y):
    """Recover a label by direct integer long division, fixing exceptional digits."""
    vx, ex = x
    vy, ey = y
    r, B, K = ax.r, ax.B, ax.K
    v = minimum(vx, vy)
    # For each axis, it is safe to fix the first reserved digit even for a
    # ramp that in fact stopped. A native coefficient needs no such treatment.
    fixed = []
    by_place = {}
    for j, weight in enumerate(v):
        own = vx[j] <= vy[j]
        if weight == ax.native[j]:
            place, sign = (j//K)*(K+2) + j % K + 2, 1
        elif j == (ex if own else ey):
            fixed.append(j)
            continue
        else:
            check(weight > 0, "unfixed zero coefficient")
            u, h = weight, 0
            while u % B == 0:
                u //= B
                h += 1
            c = 1 if own else r
            sign = 1 if u % (r*r) == c else -1
            check((u-sign*c) % (r*r) == 0 and h < j//K, "wrong stopping residue")
            place = h*(K+2) + int(not own)
        check(place not in by_place, "two digits share a residue place")
        by_place[place] = (j, sign)
    check(len(fixed) <= 2 and (r-1)*sum(v) < B**ax.g, "height range or exceptions")
    label = [(17*j*j + 11*j + 5) % r for j in range(len(v))]
    n = multiply(v, label)
    for j in fixed:
        n -= v[j]*label[j]
    for p in sorted(by_place):
        j, s = by_place[p]
        digit = (s*(n//(r**p))) % r
        check(digit == label[j], "inverse digit")
        n -= v[j]*digit
    check(n == 0, "inverse remainder")
    return len(fixed)


def stacked(ax, i):
    # Every group digit is just before a late seam of the same index.
    D = ax.P - (ax.M-5)*ax.M**i - 1
    a = ax.r**(i+2)
    check(ax.prefix(a, D) == a*ax.B - ax.r**2 + ax.c, "expected terminal plateau")
    x = D * ((ax.period-1)//(ax.P-1))
    return ax.axis(x)


def large(d):
    r, K, g = 2**d, 2*d+4, 4
    x, y = [Axis(r, 2*r, K, g, c) for c in (1, r)]
    M, P = x.M, x.P
    check(P == 16*x.B, "wrong radix")
    boundaries = [0, P**g]
    for j in range(K*g):
        q = M**j
        boundaries.extend([3*q, 5*q, x.period-(M-5)*q])
    cutoffs = 0
    peaks = []
    for ax in (x, y):
        peak = 0
        for a in (1, ax.c, r*r, ax.A//2-1, ax.A):
            # Seek the last interior positive increment by binary search.
            stop = a*ax.B-r*r+ax.c
            lo, hi = 0, P-1
            while hi-lo > 1:
                mid = (lo+hi)//2
                if ax.prefix(a, mid) >= stop:
                    hi = mid
                else:
                    lo = mid
            check(ax.prefix(a, lo) < stop == ax.prefix(a, hi), "greedy end")
            for D in (lo-1, lo, hi, hi+1, P-1):
                s = D*P**(g-1)
                for t in (s-1, s, s+1):
                    slope = ax.ramp(a, g, t+1)-ax.ramp(a, g, t)
                    check(0 <= slope <= ax.A, "cutoff slope")
                    cutoffs += 1
        for t in boundaries:
            left, _ = ax.axis(t-1)
            right, _ = ax.axis(t)
            delta = [abs(a-b) for a, b in zip(left, right) if a != b]
            check(len(delta) <= 1 and sum(delta) <= ax.A, "carry changes two digits")
            peak = max(peak, sum(delta))
            if t % ax.period:
                j = 0
                while t % M == 0:
                    t //= M
                    j += 1
                check(t % M in (3, 5) and right[j] == 0 and left[j] <= ax.A, "fold")
        peaks.append(peak)
    hist = Counter()
    for i, t in enumerate(boundaries):
        z = boundaries[(i*71+3) % len(boundaries)]
        hist[verify_column(x, x.axis(t-(i % 2)), y.axis(z-(i//2 % 2)))] += 1
    # Create equal-residue collisions. In the wrong version, swapping the two
    # folded digits at any positive group preserves the sum of their heights.
    xx, yy = stacked(x, 0), stacked(y, 1)
    verify_column(x, xx, yy)
    wrong_y = stacked(x, 1)
    bad, good = minimum(xx[0], wrong_y[0]), minimum(xx[0], yy[0])
    for h in range(1, g):
        j = h*K
        check(bad[j] == bad[j+1] == good[j] and good[j] != good[j+1], "missed collision")
        check(good[j] == (r*r-1)*x.B**(h-1)
              and good[j+1] == (r*r-r)*x.B**(h-1), "late seam values")
    return dict(d=d, K=K, groups=g, side_log2=6+(d+1)*K*g,
                boundary_pairs=2*len(boundaries), slopes=cutoffs, peak_steps=peaks,
                inverse_checks_by_fixed_digits=sorted(hist.items()),
                equal_residue_multiplicity_at_least=r**(g-1), valid_multiplicity_bound=r**2)

def two_axes():
    """All 4 by 4 minima, all equivalent arrays, every possible parent one."""
    # A word represents a row-major array, least significant bit first.
    n = 4
    rows = [15 << (4*i) for i in range(n)]
    cols = [0x1111 << i for i in range(n)]
    moves = {0}
    for g in rows + cols:
        moves |= {x ^ g for x in moves}
    pop = np.array([i.bit_count() for i in range(1 << 16)], dtype=np.int16)
    x = np.arange(1 << 16)
    best = np.minimum.reduce([pop[x ^ g] for g in moves])
    t = x[pop == best]
    count, fallback, single = 0, 0, 0
    for a in sorted(moves):
        if not a:
            continue
        s = t ^ a
        for j in range(n*n):
            if not (a >> j) & 1:
                continue
            parents = ((t >> j) & 1) != 0
            v = s[parents]
            count += len(v)
            row, col = rows[j//n], cols[j % n]
            line = np.maximum(pop[v & row], pop[v & col])
            use = line*6 >= n
            single += int(use.sum())
            other = v[~use]
            fallback += len(other)
            check(np.all(pop[other & a]*6 >= n*n), "inadequate fallback")
    check(count == single+fallback and fallback > 0, "unexercised branch")

    # Test the two cases with nontrivial numerical probability requirements.
    # n=2r. Preserving one parent coordinate can repeat the other at most twice.
    # A rectangular choice has at most four cells per pair of digits.
    for r in (32, 128, 512, 2**20):
        n = 2*r
        check(Fraction(2, (n+5)//6) <= Fraction(6,r), "line marginal")
        check(Fraction(2*n, (n*n+5)//6) <= Fraction(6,r), "array marginal")
        check(Fraction(4, (n*n+5)//6) <= Fraction(6,r*r), "array joint")
    C = 17*(1 + Fraction(12,16) + Fraction(6,256))**2
    check(C < 54 and 1/(1-C/64) < 7, "two-path geometric series")
    return dict(minima=len(t), altered_parent_tests=count, lines=single,
                fallback=fallback, contraction_numerator=str(C))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    path = ROOT/"runs"/"packing.json"
    result = dict(sources={HERE.name: hashlib.sha256(HERE.read_bytes()).hexdigest()},
                  reduced=reduced(), grouped=[large(7), large(20)], axes=two_axes())
    raw = json.dumps(result, indent=2, allow_nan=False)+"\n"
    if args.record:
        path.write_text(raw)
    else:
        check(json.loads(path.read_text()) == json.loads(raw), "different recorded result")
    print("Reduced squares", result["reduced"]["squares"], "paired marks",
          sum(row["boundary_pairs"] for row in result["grouped"]))
    print(result["axes"])


if __name__ == "__main__":
    main()
