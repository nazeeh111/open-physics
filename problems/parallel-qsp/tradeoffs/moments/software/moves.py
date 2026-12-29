"""Reproduce the large three-root example with rational arithmetic only.

An integer pair (lo, hi) encloses a natural logarithm in units of 2^-120.
No polynomial is expanded. Run in the project directory or archive anc/.
"""

import csv
from fractions import Fraction as F
from functools import lru_cache
from io import StringIO
from pathlib import Path

UNIT = 1 << 120
L = 10**12
A = F("0.7071067811835993")
B = F("-0.7071067811870533")
ROOTS = (A, B, F(1))
CASES = Path(__file__).resolve().parents[1] / "cases"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ceildiv(p, q):
    return -(-p // q)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, n):
    return (n * x[0], n * x[1]) if n >= 0 else (n * x[1], n * x[0])


def series(y):
    """Outward rounding for log(y), 1 <= y <= 2."""
    require(1 <= y <= 2, "series argument")
    v = (y - 1) / (y + 1)
    p, q = v.numerator, v.denominator
    s, t = p, q
    lo = hi = 0
    for j in range(1, 81, 2):
        num = 2 * s * UNIT
        den = t * j
        lo += num // den
        hi += ceildiv(num, den)
        s *= p * p
        t *= q * q
    # The remaining terms sum to at most 2 v^81 / (81 (1-v^2)).
    hi += ceildiv(2 * s * q * q * UNIT, 81 * t * (q * q - p * p))
    return lo, hi


LOG2 = series(F(2))


@lru_cache(None)
def log(y):
    require(y > 0, "log of nonpositive value")
    h = y.numerator.bit_length() - y.denominator.bit_length()
    r = F(y) / (F(2) ** h)
    if r < 1:
        h -= 1
        r *= 2
    return add(series(r), times(LOG2, h))


def endpoint(row, x):
    value = (0, 0)
    for u, z in zip(row, ROOTS, strict=True):
        if u:
            value = add(value, times(log(abs(x - z)), u))
    return value


def gap(row, l, r):
    """Log derivative is strictly decreasing between adjacent present roots."""
    for _ in range(144):
        x = (l + r) / 2
        slope = sum(F(u) / (x - z) for u, z in zip(row, ROOTS, strict=True) if u)
        if slope > 0:
            l = x
        elif slope < 0:
            r = x
        else:
            l = r = x
            break
    low = endpoint(row, (l + r) / 2)[0]
    high = sum(
        u * log(max(abs(r - z), abs(l - z)))[1] for u, z in zip(row, ROOTS, strict=True) if u
    )
    require(low <= high, "empty peak enclosure")
    return low, high


@lru_cache(None)
def peak(row):
    require(all(type(u) is int and u >= 0 for u in row), "invalid count")
    sites = sorted(z for u, z in zip(row, ROOTS, strict=True) if u)
    require(sites and -1 < sites[0] and sites[-1] <= 1, "site outside example")
    vals = [endpoint(row, F(-1))]
    if sites[-1] < 1:
        vals.append(endpoint(row, F(1)))
    vals.extend(gap(row, x, y) for x, y in zip(sites, sites[1:]))
    return max(z[0] for z in vals), max(z[1] for z in vals)


def decimal(u, digits=12, upward=False, unit=UNIT):
    factor = 10**digits
    v = ceildiv(u * factor, unit) if upward else (u * factor) // unit
    return ("-" if v < 0 else "") + f"{abs(v) // factor}.{abs(v) % factor:0{digits}d}"


def cost(t):
    rows = [(L + 1 + t, L - t, 0), (L - t, L + t, 1)]
    full = (2 * L + 1, 2 * L, 1)
    require([sum(row) for row in rows] == [2 * L + 1] * 2, "column degrees")
    require(tuple(map(sum, zip(*rows, strict=True))) == full, "root counts")
    amount = sum(max(0, L - u) for row in rows for u in row[:2])
    require(amount == (2 * t if t >= 0 else -1 - 2 * t), "deficit")
    out = add(add(peak(rows[0]), peak(rows[1])), times(peak(full), -1))
    require(0 <= out[1] - out[0] < UNIT // 10**17, "need tighter bounds")
    return amount, out


def moment(j):
    def chebyshev(x):
        older, newer = F(1), x
        for _ in range(1, j):
            older, newer = newer, 2 * x * newer - older
        return newer

    return ((2 * L + 1) * chebyshev(A) + 2 * L * chebyshev(B) + 1) / 2


def reproduce():
    out = StringIO()
    w = csv.writer(out, lineterminator="\n")
    w.writerow(("budget", "t", "log_lower", "log_upper", "best_t", "best_lower", "best_upper"))
    trials = {i: cost(i) for i in range(-7, 8)}
    winner = min(trials, key=lambda i: trials[i][1][1])
    require(winner == 3, "global optimum")
    for i, lower in [(0, 171656), (3, 433), (4, 576)]:
        lo, hi = trials[i][1]
        require(log(F(lower))[1] < lo and hi < log(F(lower + 1))[0], "integer labels")
    for i in [winner + 1, winner - 1]:
        require(trials[winner][1][1] < trials[i][1][0], "strict neighbor comparison")
    # Convexity then proves global optimality. At fixed t the count
    # equations force both rows. For D <= 14 all feasible t are listed.
    for d in range(15):
        i = next(t for t, (a, b) in trials.items() if a == d)
        best = min(
            (t for t, (a, b) in trials.items() if a <= d), key=lambda t: trials[t][1][1]
        )
        require(
            all(
                trials[best][1][1] < b[0]
                for t, (a, b) in trials.items()
                if a <= d and t != best
            ),
            "unresolved order",
        )
        left, right = trials[i][1]
        lo, hi = trials[best][1]
        w.writerow(
            (
                d,
                i,
                decimal(left),
                decimal(right, upward=True),
                best,
                decimal(lo),
                decimal(hi, upward=True),
            )
        )
    require(max(abs(moment(j)) for j in (1, 2, 3)) < 12, "first three")
    require(moment(4) < -(10**12), "fourth")
    return out.getvalue()


if __name__ == "__main__":
    data = reproduce()
    path = CASES / "moves.csv"
    require(data.encode("ascii") == path.read_bytes(), "changed table")
    print(data, end="")
    print("Checked 15 budgets, the global minimum and the four moment bounds.")
