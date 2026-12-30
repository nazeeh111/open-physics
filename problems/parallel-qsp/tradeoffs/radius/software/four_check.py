"""Finite certificates for three ordered sites, Python 3.12, standard library.

Check the distributed rational locations with
    python3 -BSO four_check.py

Recompute trial locations (one JSON array of decimal-free records) with
    python3 -BSO four_check.py --make

The checker uses only exact rational arithmetic. Decimal arithmetic proposes
points with --make. The number of direct endpoint comparisons does not imply
a threshold for global optimality over all possible polynomial inputs.
"""

import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

BITS, TERMS = 248, 96
UNIT = 1 << BITS
NEAR = 1 << 182
BOX = 10**20
HERE = Path(__file__).resolve().parents[1] / "cases"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def log_series(x):
    """Enclose UNIT log x on [1,2] by the odd power series."""
    need(1 <= x <= 2, "series domain")
    t = (x - 1) / (x + 1)
    p, q = t.numerator, t.denominator
    z = UNIT * p // q
    value = 0
    # Power error is below 9/8 units since (p/q)^2 <= 1/9.
    # Division loses <1 unit, then multiply each term by 2.
    for j in range(1, 2 * TERMS, 2):
        value += 2 * (z // j)
        z = z * p**2 // (q**2)
    need(3 ** (2 * TERMS + 1) > 3 * UNIT, "tail exceeds one unit")
    return value, value + 5 * TERMS + 1


LOG_TWO = log_series(F(2))


def log_bounds(x):
    """Scaled rational logarithm enclosure with sign-aware reduction."""
    need(x > 0, "logarithm domain")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2) ** e:
        e -= 1
    l, h = log_series(x / F(2) ** e)
    u, v = sorted(e * y for y in LOG_TWO)
    return l + u, h + v


def critical_data(z, v):
    """Coefficients Aa^2 - Ba + C of the stationary equation."""
    n = sum(v)
    b = sum(v[i] * (z[i - 1] + z[i - 2]) for i in range(3))
    c = sum(v[i] * z[i - 1] * z[i - 2] for i in range(3))
    return n, b, c


def critical_enclosures(z, v):
    n, b, c = critical_data(z, v)
    disc = UNIT * UNIT * (b * b - 4 * n * c)
    need(disc > 0, "two stationary points required")
    u = isqrt(disc.numerator // disc.denominator)
    output = []
    for sign in (-1, 1):
        lo, hi = sorted((b + sign * F(r, UNIT)) / (2 * n) for r in (u, u + 1))
        i = len(output)
        need(z[i] < lo <= hi < z[i + 1], "stationary bracket outside gap")
        output.append((lo, hi))
    return [(F(-1), F(-1)), *output, (F(1), F(1))]


def interval_log(x, e=0):
    x = abs(x)
    need(x > e >= 0, "distance contains zero")
    if e == 0:
        return log_bounds(x)
    return log_bounds(x - e)[0], log_bounds(x + e)[1]


def expectation(masses, intervals):
    return tuple(sum(v * r[i] for v, r in zip(masses, intervals, strict=True)) for i in (0, 1))


def peak_heights(z, v):
    heights = []
    for lo, hi in critical_enclosures(z, v):
        x, e = (hi + lo) / 2, (hi - lo) / 2
        heights.append(expectation(v, [interval_log(t - x, e) for t in z]))
    return heights


def certify_mixed(q, z, radius, side):
    """Prove the opposite endpoint maximizes each actual mixed row."""
    j = 2 if side == 1 else 0
    c, b = z[1], z[j]

    def bound(x, e):
        return expectation((q - 1, 1), [interval_log(x - t, radius + e) for t in (c, b)])

    # Critical point is also a convex combination of the unknown roots.
    critical = ((q - 1) * b + c) / q
    best = bound(-side, 0)[0]
    need(best > max(bound(side, 0)[1], bound(critical, radius)[1]), "mixed peak unresolved")


def verify(k, q, r, s, nums):
    need(all(type(u) is int for u in (k, q, r, s)), "integer counts required")
    need(type(nums) is list, "expected a list")
    need(k >= r + s and r >= 1 and s >= 1 and q >= 2, "bad counts")
    need(len(nums) == 3 and all(type(t) is int for t in nums), "expected three integers")
    z = [F(t, NEAR) for t in nums]
    need(-1 < z[0] < z[1] < z[2] < 1, "wrong order")
    a, b = F(r, k), F(s, k)
    v = [b, q - a - b, a]
    peaks = peak_heights(z, v)
    residual = sum(max(y[1] - x[0], x[1] - y[0]) for x, y in zip(peaks, peaks[1:]))
    need(0 <= residual < F(UNIT, 10**28), "peak heights do not agree sufficiently")
    # The peak difference bound implies |z_i - zeta_i| <= radius.
    radius = residual / (2 * min(v) * UNIT)
    for side in (-1, 1):
        certify_mixed(q, z, radius, side)
    if r == s:
        need(nums[0] == -nums[2] and nums[1] == 0, "symmetric trial expected")
    elif r > s:
        need(z[1] + radius < 0, "pure row has wrong polarity")
    else:
        need(z[1] - radius > 0, "pure row has wrong polarity")
    odds = [log_bounds((1 + t) / (1 - t)) for t in z]
    lo, hi = expectation([0, a * (q - 1), a], odds)
    # The prescribed endpoint value may be lower than the attainable value
    # for a reversed pair with positive pure mass. Keep these distinct.
    lo = (lo - residual) / UNIT
    hi = (hi + residual) / UNIT
    return lo, hi, radius


def solve3(matrix, rhs):
    m = [[*row, y] for row, y in zip(matrix, rhs, strict=True)]
    for i in range(3):
        c = m[i][i]
        m[i] = [v / c for v in m[i]]
        for j in range(3):
            if i != j:
                m[j] = [u - m[j][i] * v for u, v in zip(m[j], m[i], strict=True)]
    return [row[-1] for row in m]


def propose(k, q, r, s):
    """Numerical search only. The checker uses no Newton assumptions."""
    from decimal import Decimal as D
    from decimal import localcontext

    with localcontext() as ctx:
        ctx.prec = 142
        a, b = D(r) / k, D(s) / k
        v = (b, q - a - b, a)
        d = D(".28")
        for _ in range(8):
            d -= (1 + d + d.ln()) * d / (1 + d)
        l = D(2 * q).ln()
        coeff = (a - b) * (l + 1 + d) - a * a.ln() + b * b.ln()
        y = (coeff / q).exp()
        z = [-1 + b * d / q, (1 - y) / (1 + y), 1 - a * d / q]
        for _ in range(16):
            n, bb, c = critical_data(z, v)
            disc = (bb * bb - 4 * n * c).sqrt()
            peaks = [D(-1), (bb - disc) / (2 * n), (bb + disc) / (2 * n), D(1)]
            vals = [sum(w * abs(x - t).ln() for w, t in zip(v, z, strict=True)) for x in peaks]
            rhs = [x - y for x, y in zip(vals, vals[1:])]
            if max(map(abs, rhs)) < D("1e-75"):
                break
            jac = [
                [w * (1 / (t - y) - 1 / (t - x)) for w, t in zip(v, z, strict=True)]
                for x, y in zip(peaks, peaks[1:])
            ]
            change = solve3(jac, rhs)
            scale = D(1)
            while True:
                nxt = [x + scale * y for x, y in zip(z, change, strict=True)]
                if -1 < nxt[0] < nxt[1] < nxt[2] < 1:
                    break
                scale /= 2
                need(scale > D("1e-6"), "Newton step too large")
            z = nxt
        nums = [int((x * NEAR).to_integral_value()) for x in z]
        if r == s:
            nums[1] = 0
            nums[2] = -nums[0]
        return nums


def cases():
    # All branches for k=8, D=11/8. The strict total is r+s<=4.
    for q in (2, 4, 16, 256, 4096, 10**8, 10**16):
        for r in range(1, 4):
            for s in range(1, 5 - r):
                yield 8, q, r, s
    for q in (4, 8, 64, 10**6, 10**12):
        # Even, odd, both orientations, threshold and near-baseline probes.
        for k, r, s in [
            (4, 2, 2),
            (3, 2, 1),
            (3, 1, 2),
            (100, 99, 1),
            (4096, 1448, 250),
            (10**20, 5 * 10**19, 5 * 10**19 - 1),
        ]:
            yield k, q, r, s


def check_grid():
    """Check the discrete maximization and the fixed-width rounding rule."""
    count = 0
    for k in range(2, 162):
        best = 0
        for m in range(2, k + 1):
            best = max(best, max(r * (k + m - 2 * r) for r in range((m + 1) // 2, m)))
            lo = m // 2 + 1
            hi = m - 1
            candidates = {min(hi, max(lo, r)) for r in ((k + m) // 4, (k + m + 3) // 4)}
            pred = max(
                [k * (m // 2)] + [r * (k + m - 2 * r) for r in candidates if lo <= r <= hi]
            )
            need(pred == best, "integer maximum disagrees")
            count += 1
        need(best == 2 * (k * k // 4), "full grid maximum")
    return count


def print_bounds(lo, hi):
    def show(n):
        return f"{n // BOX}.{n % BOX:020d}"

    return "[" + show((lo * BOX) // 1) + ", " + show(-((-hi * BOX) // 1)) + "]"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--make", action="store_true")
    opts = ap.parse_args()
    if opts.make:
        results = []
        for key in cases():
            nums = propose(*key)
            try:
                verify(*key, nums)
            except (ValueError, ArithmeticError) as exc:
                raise ValueError(key) from exc
            results.append([*key, nums])
        print(json.dumps(results, separators=(",", ":")))
        return

    print("Integer grid checks", check_grid())
    raw = json.loads((HERE / "points.json").read_text(encoding="utf-8"))
    grids = {}
    worst = F(0)
    for key, entry in zip(cases(), raw, strict=True):
        need(
            type(entry) is list
            and len(entry) == 5
            and all(type(i) is int for i in entry[:-1])
            and [*key] == entry[:-1],
            "wrong inventory",
        )
        k, q, r, s = key
        lo, hi, radius = verify(*key, entry[-1])
        worst = max(worst, radius)
        if k == 8:
            grids.setdefault(q, {})[r, s] = (lo, hi)
        if (k == 4 and q == 64) or (k == 3 and q == 8):
            print("k,q,r,s", key, "V", print_bounds(lo, hi))
    for q, grid in grids.items():
        winner = max(grid, key=grid.get)
        need(winner == (3, 1), "wrong maximizing branch")
        need(
            len(grid) == 6 and all(8 * 2 - 11 > r + s and q >= 2 for r, s in grid),
            "wrong strict grid",
        )
        lo, hi = grid[winner]
        need(lo > max(v[1] for key, v in grid.items() if key != winner), "unresolved maximum")
        if q == 256:
            need(
                244190815562692599454 <= lo * BOX <= hi * BOX <= 244190815562692599455,
                "paper interval disagrees",
            )
        print("k=8 q=", q, "winning pair", winner, "V", print_bounds(lo, hi))
    need(worst < F(1, 10**26), "site enclosure too wide")
    print("Certified", len(raw), "branches, position errors below 10^-26.")
    print("These checks do not locate the asymptotic threshold.")


if __name__ == "__main__":
    main()
