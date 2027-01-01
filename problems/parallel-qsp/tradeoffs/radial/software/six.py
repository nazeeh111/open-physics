"""Six signed tests and a candidate split for three exact dyadic inputs.

Root, probe and count data are reconstructed deterministically by integer
arithmetic. Run with --json to print the data and the lower-test weights.
All logarithms are natural except for the lines labeled log2.
"""

from functools import lru_cache
from itertools import pairwise
from math import isqrt

from records import verify


def check(flag, reason):
    if not flag:
        raise ArithmeticError(reason)


def det(columns):
    """Bareiss determinant of integer columns, with pivoting."""
    a = [list(x) for x in columns]
    sign = prev = 1
    n = len(a)
    for i in range(n - 1):
        if not a[i][i]:
            j = next((k for k in range(i + 1, n) if a[k][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                num = pivot * a[j][k] - a[j][i] * a[i][k]
                check(num % prev == 0, "inexact determinant division")
                a[j][k] = num // prev
        prev = pivot
    return sign * a[-1][-1]


def fixed(logvalue, D, places=7, upper=False):
    scale = 10**places
    v = logvalue * scale // D if not upper else -((-logvalue * scale) // D)
    return (
        ("-" if v < 0 else "")
        + str(abs(v) // scale)
        + "."
        + str(abs(v) % scale).zfill(places)
    )


def example(B):
    """Compute one exact input, one feasible allocation and a signed lower bound.

    Positions and log endpoints are measured in units of 1/D.
    Multiplicities are integers in their natural units.
    """
    check(B >= 128 and B % 4 == 0, "choose exponent divisible by four")
    P = B + 144
    D = 1 << P
    N = 1 << B
    terms = P // 3 + 4
    check(3 ** (2 * terms + 1) > 4 * D, "tail")

    def mant(a, b):
        # Input 1<=a/b<=2. Lower bound by a floor at each step
        # of the odd-power series. Power error <9/8 units by ratio
        # <=1/9. Per-term log error <4 units, tail <1.
        check(b <= a <= 2 * b, "mantissa")
        r = a - b
        s = a + b
        u = D * r // s
        r *= r
        s *= s
        value = 0
        for j in range(terms):
            value += 2 * u // (2 * j + 1)
            u = u * r // s
        return value, value + 4 * terms + 1

    ln2_lo, ln2_hi = mant(2, 1)

    @lru_cache(maxsize=12000)
    def log(x):
        # Enclose log(x/D), integers in units 1/D.
        check(x > 0, "log zero")
        e = x.bit_length() - 1 - P
        lo, hi = mant(x, 1 << (P + e))
        return (
            (lo + e * ln2_lo, hi + e * ln2_hi)
            if e >= 0
            else (lo + e * ln2_hi, hi + e * ln2_lo)
        )

    def size(j):
        value = (1 << (B // 2)) * D**j // (B * ln2_hi) ** j
        check(
            value == (1 << (B // 2)) * D**j // (B * ln2_lo) ** j,
            "multiplicity ambiguity",
        )
        return value

    m = size(4)
    M = size(2)
    weights = 2 * m - 1, 2 * M
    h = [isqrt(v * D * D // (32 * N)) for v in weights]
    a = isqrt(D * D // 2)
    eta = D >> (B // 2)
    centers = [a + h[0], a - h[0], -a + h[1], -a - h[1]]
    z = centers[0]

    def logs(x, t):
        return log(abs(x - t))[0]

    def baseline(i, x):
        local = i // 2
        r = a if local == 0 else -a
        # Twice S, rounded by bounded integer log errors.
        return (
            2 * N * (logs(x, -D) + logs(x, D) + 2 * logs(x, 0))
            + weights[local] * log(h[local])[0]
            + weights[1 - local] * logs(x, -r)
            + log(abs(x - z) if x != z else eta)[0]
        )

    s = [baseline(i, x) for i, x in enumerate(centers)]
    c = a * (s[0] + s[1] - s[2] - s[3]) // (16 * N * D)

    def shifted(i):
        # (h_i/b_i) * ((S_{i,+}-S_{i,-})/2 + 2 N c h_i/a²).
        correction = (s[2 * i] - s[2 * i + 1]) * a * a + 8 * N * c * h[i] * D
        shift = h[i] * correction // (2 * weights[i] * D * a * a)
        return (a if i == 0 else -a) + shift

    tp, tm = shifted(0), shifted(1)
    roots = [-D, D, c, tm, tp, z]
    counts = [2 * N, 2 * N, 4 * N, 2 * M, 2 * m - 1, 1]
    other = [N, N, 2 * N, M, m, 0]
    marked = [u - v for u, v in zip(counts, other)]
    check(sum(other) == sum(marked) and min(marked) > 0, "counts")
    check(-D < tm < c < tp < z < D, "order")
    gap = eta // (2 * B)
    points = [z, z + gap, centers[1], centers[2], centers[2] + gap, centers[3]]
    check(len(set(points)) == 6 and set(roots) & set(points) == {z}, "probes")
    check(all(-D < x < D for x in points), "probe interval")
    # The marked log at z is never used. Store an integer placeholder.
    values = [[logs(x, t) if x != t else 0 for t in roots] for x in points]

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    def norm(counts):
        # Bracket one critical point in every consecutive-root gap.
        active = sorted((t, r) for t, r in zip(roots, counts) if r)

        def slope(x):
            num = 0
            den = 1
            for t, r in active:
                num = num * (x - t) + r * den
                den *= x - t
            return (num > 0) == (den > 0) if num else False

        def bound(lo, hi, j):
            extreme = min if j == 0 else max
            return sum(r * log(extreme(abs(t - lo), abs(t - hi)))[j] for t, r in active)

        lows = []
        highs = []
        for (a, _), (b, _) in pairwise(active):
            lo = a
            hi = b
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if slope(mid):
                    lo = mid
                else:
                    hi = mid
            check(a < lo <= hi < b, "bracket")
            lows.append(bound(lo, hi, 0))
            highs.append(bound(lo, hi, 1))
        low = max(lows)
        high = max(highs)
        check(0 <= high - low and (high - low) * 10**12 < D, "norm precision")
        return low, high

    # Nominal contrast parameters in units 1/D.
    A = log(2 * h[0])[0] - log(eta)[0]
    Lam = log(D + a)[0] - log(D - a)[0]
    # Candidate counts. The unmarked child receives t+s additional
    # entries at -1, t-s at +1 and gives up 2t central roots.
    s = (2 * ln2_lo - A + 4 * Lam) // (8 * Lam)
    difference = abs(8 * Lam * s + A - 2 * ln2_lo)
    t = max(0, a * (A - difference) // (16 * (h[0] + h[1]) * D))
    change = [t + s, t - s, -2 * t, 0, 0, 0]
    f = [v + w for v, w in zip(other, change)]
    g = [v - w for v, w in zip(marked, change)]
    check(min(f + g) >= 0 and sum(f) == sum(g), "feasible counts")
    check(min(f[:2] + g[:2]) > 0 and f[-1] == 0 and g[-1] == 1, "sides and marker")
    check([i + j for i, j in zip(f, g)] == counts, "partition")
    pl, ph = norm(counts)
    _, fh = norm(f)
    _, gh = norm(g)
    upper = fh + gh - pl

    # An integer vector W annihilates the five constraint columns.
    # Identity is checked on the truncated log values exactly.
    cols = [[1] + [row[j] - row[2] for j in (0, 1, 3, 4)] for row in values]
    w = [(-1) ** i * det(cols[:i] + cols[i + 1 :]) for i in range(6)]
    check(any(w) and all(dot(col, w) == 0 for col in zip(*cols)), "annihilator")
    if w[0] < 0:
        w = [-x for x in w]
    check(w[0] > 0, "unmarked test")
    # Positive rows test the factor without a marker. Negative rows
    # test its complement. Equal weighted sums for all ordinary sites
    # reduce the unknown counts in the former factor to their total q.
    mass = sum(max(x, 0) for x in w)
    full = sum(-x * dot(counts, values[i]) for i, x in enumerate(w) if x < 0)
    ordinary = sum(x * values[i][2] for i, x in enumerate(w))
    low = (full + sum(f) * ordinary) // mass - ph
    check(0 < low <= upper, "contradictory bounds")
    return {
        "B": B,
        "denominator": D,
        "root_numerators": roots,
        "counts": counts,
        "unmarked_counts": f,
        "test_numerators": points,
        "test_weights": w,
        "s": s,
        "t": t,
        "ln_K_lower": fixed(low, D),
        "ln_K_upper": fixed(upper, D, upper=True),
        "log2_K_lower": fixed(low, ln2_hi),
        "log2_K_upper": fixed(upper, ln2_lo, upper=True),
    }


def table(cases):
    rows = [
        r"\begin{tabular}{rrr}",
        r"\toprule",
        r"$B$ & Lower bound for $\log_2 K_2$ & Upper bound for $\log_2 K_2$\\",
        r"\midrule",
    ]
    for row in cases:
        cells = [str(row[field]) for field in ("B", "log2_K_lower", "log2_K_upper")]
        rows.append(" & ".join(cells) + r"\\")
    return "\n".join(rows + [r"\bottomrule", r"\end{tabular}", ""])


if __name__ == "__main__":
    results = [example(j) for j in (128, 256, 512)]
    if verify("six", results, table(results)):
        for row in results:
            print(
                "B",
                row["B"],
                "ln K",
                row["ln_K_lower"],
                row["ln_K_upper"],
                "log2 K",
                row["log2_K_lower"],
                row["log2_K_upper"],
            )
