"""Certify the optimum for six two-factor band examples.
Use factor exchange to orient the larger signed count to the positive
test. For each pair of counts select the smallest sites in both bands.
Every product at ordered tests is minimized by that same assignment.
"""

from fractions import Fraction as Q
from math import prod

from records import verify


def check(p, msg):
    if not p:
        raise ArithmeticError(msg)


def decimals(lo, hi, d=12):
    v = lo * 10**d // 1
    check(v == hi * 10**d // 1, "round ambiguity")
    return f"{v // 10**d}." + str(v % 10**d).zfill(d)


def case(m, pattern="grid"):
    """Bracket the optimal ratio for q=2m^2, b=2m-1 and one extra left root."""
    check(m >= 8, "the verifier uses m at least eight")
    q = 2 * m * m
    b = 2 * m - 1
    step = 1 << 76
    S = step * b * q
    X = (m - 1) * S // m
    check(q * X * X == (q - 2 * b) * S * S, "test point")

    # (x+a)^(2q) = b(x-a)^(2q). All distances below are in units 1/S.
    def test(a):
        return (X + a) ** (2 * q) > b * (X - a) ** (2 * q)

    center_lo = 0
    center_hi = S // 4
    check(not test(center_lo) and test(center_hi), "central bracket")
    while center_hi - center_lo > 1:
        p = (center_lo + center_hi) // 2
        if test(p):
            center_hi = p
        else:
            center_lo = p
    # all sites except center, with multiplicity
    neg = sorted(
        [-S + i * step for i in range(1, b + 1) for _ in [1, 2]] + [-S + b * step]
    )
    pos = sorted([S - i * step for i in range(1, b + 1) for _ in [1, 2]])
    # In the two concentrated examples all entries of one band are
    # at index 1 and all of the other at index b. The counts are fixed.
    if pattern != "grid":
        check(pattern in {"1,b", "b,1"}, "band pattern")
        first, second = (1, b) if pattern == "1,b" else (b, 1)
        neg = [-S + first * step] * len(neg)
        pos = [S - second * step] * len(pos)
    inner = S - b * step
    C = 2 * q - len(neg) - len(pos)

    def peak(roots, c, sign):
        # For 1/2<=u<=inner, write the oriented log as sum
        # log|u-site|, with c copies of one central coordinate in
        # [center_lo,center_hi] in the positive branch, [-center_hi,-center_lo] after reflection.
        row = [sign * t for t in roots]
        upper_z, lower_z = (
            (center_lo, center_hi) if sign == 1 else (-center_hi, -center_lo)
        )

        def deriv(w):
            # Sign by directed fixed point inverse bounds.
            den = 1 << 216
            low = c * (den // (w - upper_z)) + sum(den // (w - t) for t in row)
            if low >= 0:
                return True
            if low + len(row) + c <= 0:
                return False
            return Q(c, w - upper_z) + sum(Q(1, w - t) for t in row) >= 0

        low = S // 2
        high = inner
        while high - low > 1:
            mid = (low + high) // 2
            if deriv(mid):
                low = mid
            else:
                high = mid
        value = (low - lower_z) ** c * prod(abs(low - t) for t in row)

        def cap(x, y):
            return max(abs(x - upper_z), abs(y - upper_z)) ** c * prod(
                max(abs(x - t), abs(y - t)) for t in row
            )

        ceiling = max(
            cap(low, high),
            cap(inner, S),
            cap(0, S // 2),
            max(abs(lower_z), abs(S // 2 - lower_z)) ** c
            * prod(max(abs(t), abs(S // 2 - t)) for t in row),
        )
        check(0 < value <= ceiling, "invalid critical interval")
        return value, ceiling

    full_rows = [peak(neg + pos, C, z) for z in [1, -1]]
    full_lo, full_hi = max(x[0] for x in full_rows), max(x[1] for x in full_rows)

    # i-j>=1 representative, since the total signed count is one.
    # Prefix A at x and complement B at -x.
    def cross(row):
        return [
            prod(abs(X - t) for t in row[:i]) * prod(abs(-X - t) for t in row[i:])
            for i in range(len(row) + 1)
        ]

    left, right = cross(neg), cross(pos)
    center = {
        c: (X - center_hi) ** c * (X + center_lo) ** (C - c)
        for c in range(max(0, C - q), min(q, C) + 1)
    }
    candidates = sorted(
        (left[i] * right[j] * center[q - i - j], i, j)
        for i in range(len(left))
        for j in range(len(right))
        if i > j and q - i - j in center
    )
    low = None
    best = None
    winner = None
    survivors = 0
    bounds = []
    # Each lower bound applies to all assignments of the given counts.
    # The upper bounds use the actual assignment by initial segments.
    for start, i, j in candidates:
        if best is not None and start > best:
            break
        survivors += 1
        c = q - i - j
        first = neg[:i] + pos[:j]
        second = neg[i:] + pos[j:]
        f = peak(first, c, 1)
        g = peak(second, C - c, -1)
        lower = max(start, f[0] * g[0])
        if low is None or lower < low:
            low = lower
        bounds.append((lower, i, j))
        if best is None or lower < best:
            upper = max(f[1], peak(first, c, -1)[1]) * max(
                g[1], peak(second, C - c, 1)[1]
            )
            check(upper >= lower, "lower")
            if best is None or upper < best:
                best = upper
                winner = i, j
    active = [(i, j) for d, i, j in bounds if d <= best]
    check(active == [(b + 1, b)] and winner == active[0], "winner")
    # Any different assignment in the surviving cell has an inverted
    # pair of distinct sites. At the two common optimizing branch tests
    # the derivative of log distance ratio wrt the site is >=1/4.
    # Therefore it costs a factor >=1+1/(4bq), exceeding the upper bound.
    check(low * (4 * b * q + 1) > best * (4 * b * q), "strict inversion")
    return {
        "pattern": pattern,
        "m": m,
        "q": q,
        "b": b,
        "denominator": S,
        "center_lower_numerator": center_lo,
        "center_upper_numerator": center_hi,
        "count_pairs": len(candidates),
        "refined_pairs": survivors,
        "winning_left": winner[0],
        "winning_right": winner[1],
        "first_factor_left_indices": [(t + S) // step for t in neg[: winner[0]]],
        "first_factor_right_indices": [(S - t) // step for t in pos[: winner[1]]],
        "ratio_truncated": decimals(Q(low, full_hi), Q(best, full_lo)),
    }


def table(cases):
    rows = [
        r"\begin{tabular}{lrrrrr}",
        r"\toprule",
        r"Bands & $q$ & $b$ & Count pairs & Refined & $K_2$ truncated\\",
        r"\midrule",
    ]
    for row in cases:
        cells = [
            str(row[field])
            for field in ("q", "b", "count_pairs", "refined_pairs", "ratio_truncated")
        ]
        label = "Grid" if row["pattern"] == "grid" else "$(" + row["pattern"] + ")$"
        rows.append(" & ".join([label] + cells) + r"\\")
    return "\n".join(rows + [r"\bottomrule", r"\end{tabular}", ""])


if __name__ == "__main__":
    results = [case(m) for m in (8, 10, 12, 16)]
    results.extend(case(8, p) for p in ("1,b", "b,1"))
    if verify("bands", results, table(results)):
        for row in results:
            print(
                row["pattern"],
                "q",
                row["q"],
                "count pairs",
                row["count_pairs"],
                "refined",
                row["refined_pairs"],
                "winner",
                (row["winning_left"], row["winning_right"]),
                "K_2 truncated",
                row["ratio_truncated"],
            )
