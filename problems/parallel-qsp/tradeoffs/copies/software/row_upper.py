"""Verify the continuous guarantee on the interval 0.975 to 0.99.

Only the proposal of the two acceptance thresholds uses floating point.
Integer inequalities check each choice and every transition.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path

from row_estimate import COEFF, N, response
from row_mass import C, require, strip

GRID = 2
LEFT, RIGHT = N * 39 // 20, N * 99 // 50
STEP = 3 * GRID
SCALE = 1 << 20
OUT = 10**18
GOAL = Q(1, 20)
MARGIN = 60 * 10**9
D = 2 * SCALE**2


def fixed(a, b):
    """Round 10^18 f(a/b) down exactly."""
    return C.numerator * OUT * a**124 * (b * b - a * a) ** 4 // (C.denominator * b**132)


def propose(s, sign, level):
    """Find lower (-) or upper (+) acceptance endpoint in count units."""
    x = s / (GRID * N)
    y = x + sign * 0.0002
    val = level / OUT - sign * (0.01 - (MARGIN + 200_000_000) / OUT)
    for _ in range(7):
        t = float(C) * y**124 * (1 - y * y) ** 4
        u = (100 * t - 50) / 29
        v = t + max(0, 1 - u**8) ** 2 * sum(c * u**j for j, c in enumerate(COEFF)) / 10**6
        der = t * (124 / y - 8 * y / (1 - y * y))
        y += (val - v) / der
    return round(y * N * SCALE)


def endpoint(s, sign, level, r):
    direct = r is not None
    if not direct:
        r = propose(s, sign, level)
    require(type(r) is int, "endpoint must be an integer")
    for _ in range(60):
        require(974 * N * SCALE < 1000 * r < 991 * N * SCALE, "wrong branch")
        u = Q(fixed(r, N * SCALE), OUT)
        z = response(u)
        v = z.numerator * OUT // z.denominator
        # H has derivative at most 5/4. Five units cover both roundoffs.
        if -sign * (v - level) + 5 <= OUT // 100 - MARGIN:
            return r
        require(not direct, "threshold certificate fails")
        r -= sign * 16
    raise ValueError(("threshold", s))


def risk(s, left, right):
    base, _, upper, lower_total, _, rest = strip(N, s, GRID * N)
    pref = [0, *accumulate(upper)]

    def upper_tail(b):
        j, t = divmod(b, SCALE)
        i = j - base
        require(0 <= i < len(upper) - 1, "upper threshold outside strip")
        return (
            D * (pref[-1] - pref[i + 2])
            + (SCALE - t) ** 2 * upper[i]
            + (D - t * t) * upper[i + 1]
        )

    j, t = divmod(left, SCALE)
    i = j - base
    require(0 <= i < len(upper) - 1, "lower threshold outside strip")
    low = D * pref[i] + (D - (SCALE - t) ** 2) * upper[i] + t * t * upper[i + 1]
    high = upper_tail(right)
    extra = upper_tail(right - SCALE) - high
    require(extra >= 0, "tail comparison")
    # beta(x) is decreasing. Use a common upper bound for both adjacent cells.
    x = max(LEFT, s - STEP)
    num = GRID * N - x
    den = 2 * x - GRID * N
    return Q(den * (low + high + 2 * D * rest) + num * extra, den * D * lower_total)


def node(s, pair):
    v = fixed(s, GRID * N)
    a, b = endpoint(s, -1, v, pair[0]), endpoint(s, 1, v, pair[1])
    require(a < b, "reversed interval")
    require(b * GRID >= (s + 2 * GRID) * SCALE, "use of the previous mass")
    r = risk(s, a, b)
    return s, a, b, r


TABLE = Path(__file__).resolve().parent.parent / "cases/thresholds.json"


def certify(start=0, end=None, progress=500, table=TABLE, save=None):
    require(LEFT * 20 == 39 * N and RIGHT * 50 == 99 * N, "grid endpoints")
    count = (RIGHT - LEFT + STEP - 1) // STEP
    if end is None:
        end = count
    require(0 <= start < end <= count, "partition")
    if table is not None:
        data = json.loads(Path(table).read_text(encoding="utf-8"))
        require(type(data) is list and len(data) == count + 1, "threshold count")
        require(all(type(pair) is list and len(pair) == 2 for pair in data), "threshold format")
    else:
        data = [[None, None] for _ in range(count + 1)]
    if save is not None:
        require(start == 0 and end == count and table is None, "save a full fresh search only")
    prev = None
    worst, location = Q(0), 0
    peak_diff = Q(0)
    slopes = [Q(2), Q(0)]
    for k in range(start, end + 1):
        if table is not None:
            require(all(type(t) is int for t in data[k]), "integer thresholds")
        rec = node(min(RIGHT, LEFT + STEP * k), data[k])
        s, a, b, v = rec
        data[k] = [a, b]
        if prev:
            sp, ap, bp, vp = prev
            step = Q(s - sp, GRID)
            aa, bb = Q(a - ap, SCALE) / step, Q(b - bp, SCALE) / step
            require(Q(4, 5) <= min(aa, bb) and max(aa, bb) <= Q(6, 5), ("slope", s, aa, bb))
            slopes = [min(slopes[0], aa, bb), max(slopes[1], aa, bb)]

            # Bound second derivatives using v >= 16,000 and sqrt(v) >= 126.
            def curvature(alpha):
                return ((alpha - 1) ** 2 + Q(1, N)) * Q(2, 5 * 16000) + (
                    2 + 2 * abs(alpha)
                ) * Q(1, 2 * 126 * 16000)

            extra = (curvature(aa) + curvature(bb)) * step**2 / 8
            peak_diff = max(peak_diff, extra)
            total = max(vp, v) + extra
            if total > worst:
                worst, location = total, k
        prev = rec
        if progress and k % progress == 0:
            print(
                "grid",
                k,
                count,
                "risk up to",
                int(worst * 10**12) + 1,
                "at",
                location,
                flush=True,
            )
    print("cells", start, end, "of", count, "slopes", *slopes)
    print("max interpolation charge in 10^-12 units", int(peak_diff * 10**12) + 1)
    print("max certified risk in 10^-12 units", int(worst * 10**12) + 1, "cell", location)
    require(worst < GOAL, "worst-case guarantee")
    if save is not None:
        with Path(save).open("x", encoding="utf-8") as output:
            output.write("[\n" + ",\n".join(json.dumps(row) for row in data) + "\n]\n")
    return worst


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--end", type=int)
    parser.add_argument("--progress", type=int, default=500)
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--search", action="store_true", help="compute new acceptance thresholds"
    )
    source.add_argument("--table", type=Path, default=TABLE)
    parser.add_argument(
        "--save", type=Path, help="save a new certified table from a full search"
    )
    opt = parser.parse_args()
    certify(opt.start, opt.end, opt.progress, None if opt.search else opt.table, opt.save)
