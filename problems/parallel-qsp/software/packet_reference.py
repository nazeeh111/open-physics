"""Cross-check the endpoint examples against certified optima at up to three sites."""

from argparse import ArgumentParser
from csv import DictWriter
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from io import StringIO
from math import isqrt
from pathlib import Path

from countcuts_check import binary_log
from packet_batch import CASES, instance, stem, tuning
from packet_prices import verify
from packet_split import propose
from solve import save
from verify import read, require

# The triangle reader uses natural logs. Enclose log(2) by the series
# 2*atanh(1/3), bounding the omitted terms by a geometric tail.
LN2 = sum(Q(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(96))
LN2_HI = LN2 + Q(3, 3**193)


def log_bounds(x, p):
    q = Q(x)
    lo = binary_log(q.numerator, p) - binary_log(q.denominator, p)
    return lo - 2, lo + 2


def side(a, r, s, h, p):
    # Enclose the full log2 peak of t^r (2-t)^s (a-t)^h on [0,a].
    if not r:
        lo, hi = log_bounds(a, p)
        return s * (1 << p) + h * lo, s * (1 << p) + h * hi
    unit = 1 << p
    lo, hi = 0, unit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        t = a * mid / unit
        # Positive denominators for all probes.
        if r * (2 - t) * (a - t) > s * t * (a - t) + h * t * (2 - t):
            lo = mid
        else:
            hi = mid
    l, z = a * lo / unit, a * hi / unit
    return (
        sum(m * log_bounds(x, p)[0] for m, x in ((r, l), (s, 2 - z), (h, a - z))),
        sum(m * log_bounds(x, p)[1] for m, x in ((r, z), (s, 2 - l), (h, a - l))),
    )


def tuned(spec, bits):
    """Prove opposite signs on either side of the rational background root."""
    z = spec["types"]
    c, h = Q(z[0][0]), z[0][2]
    require(
        z[0][1] == 0 and z[1][:2] == [-1, 0] and (len(z) == 2 or z[2][:2] == [1, 0]),
        "sites",
    )
    m, l = z[1][2], z[2][2] if len(z) == 3 else 0
    for e in (-1, 1):
        u = c + Q(2 * e, 1 << bits)
        require(abs(u) < Q(1, 4), "tuning range")
        a, b = side(1 + u, m, l, h, bits + 32)
        x, y = side(1 - u, l, m, h, bits + 32)
        require(b < x if e < 0 else y < a, "unconfirmed peak tuning")


def odd_floor(t):
    """Nearest odd, breaking even-integer ties upwards."""
    return 2 * (int(t) // 2) + 1


def pell_data(power):
    # Confirm the counts chosen by Decimal with separate dyadic inequalities.
    n = 1 << power
    with localcontext() as ctx:
        ctx.prec = power + 40
        l = odd_floor(D(2 * n) ** (1 - 1 / D(2).sqrt()))
    m = odd_floor(isqrt(2 * n))
    require((m - 1) ** 2 <= 2 * n <= (m + 1) ** 2, "m")
    p = power + 60
    unit = 1 << p
    a = isqrt(unit * unit // 2)
    require(
        log_bounds(l - 1, p)[1] < (power + 1) * (unit - a - 1)
        and (power + 1) * (unit - a) < log_bounds(l + 1, p)[0],
        "l",
    )
    return n, m, l


def phase_data(t, lam):
    n, m, w = 1 << (4 * t - 1), 1 << (2 * t), 1 << t
    with localcontext() as ctx:
        ctx.prec = t + 35
        l = odd_floor(w - D(lam) * (D(w) * D(n).ln()).sqrt())
    if not Q(lam):
        require(l == w + 1, "phase tie")
    else:
        u = Q(lam) ** 2 * w * (4 * t - 1)
        require(
            0 <= w - l - 1
            and (w - l - 1) ** 2 < u * LN2 <= u * LN2_HI < (w - l + 1) ** 2,
            "rounding",
        )
    return n, m, l


def forecasts(n, m, l):
    """Two asymptotic candidates, using the leading approximation for A."""
    with localcontext() as ctx:
        ctx.prec = 80
        target = 8 * l * (D(2 * n) / m).ln()
        u, v = 1, 1
        while True:
            a, b = 3 * u + 4 * v, 2 * u + 3 * v
            if (a + b * D(2).sqrt()) ** 3 >= target:
                return ((u, v), (a, b))
            u, v = a, b


def cases():
    for params in CASES:
        if params[4] == 1:
            yield stem(params), instance(*params), 102
    for power in (24, 32, 40, 48, 56, 64, 72, 80, 96, 120, 160, 200, 256):
        n, m, l = pell_data(power)
        bits = power + 55
        yield (
            f"pell-{power}",
            {
                "k": 2,
                "types": [
                    [str(tuning(n, m, l, bits)), 0, n - m - l],
                    [-1, 0, m],
                    [1, 0, l],
                ],
            },
            bits,
        )
    for power in (32, 64, 96, 128, 192, 256):
        n = 1 << power
        l = 4 * int(power * LN2 / 4)
        require(l < power * LN2 and power * LN2_HI < l + 4, "log example")
        m = 2 * l + 1
        bits = power + 55
        yield (
            f"log-{power}",
            {
                "k": 2,
                "types": [
                    [str(tuning(n, m, l, bits)), 0, n - m - l],
                    [-1, 0, m],
                    [1, 0, l],
                ],
            },
            bits,
        )
    for t in (8, 12, 20, 32):
        for lam in ("0", "0.25", "0.5", "1"):
            n, m, l = phase_data(t, lam)
            bits = 4 * t + 54
            yield (
                f"phase-{t}-{lam}",
                {
                    "k": 2,
                    "types": [
                        [str(tuning(n, m, l, bits)), 0, n - m - l],
                        [-1, 0, m],
                        [1, 0, l],
                    ],
                },
                bits,
            )


def compare(result, report):
    cost = result["log_K"]
    a, b = cost["minimum"]
    unit = 1 << cost["denominator_power"]
    require(result["exact_choice"] and result["row_norms"] <= 6, "triangle")
    lo, hi = report["balanced"]["squared_log"]
    div = 2 << report["bits"]
    require(
        lo * LN2 * unit <= b * div and hi * LN2_HI * unit >= a * div,
        "independent norm disagreement",
    )


def rates(spec):
    """The three-site cyclic assignment, with all end lists starting at bin 0."""
    k = spec["k"]
    n = sum(r[2] for r in spec["types"])
    require(n % k == 0 and n // k >= 12, "full-capacity example")
    rows = []
    for j in range(k):
        tail = [(m + k - 1 - j) // k for a, h, m in spec["types"][1:]]
        rows.append([n // k - sum(tail), *tail])
    return rows


def run(folder, build=False):
    from triangle_check import verify as verify_triangle

    if build:
        folder.mkdir(parents=True, exist_ok=True)
    buf = StringIO()
    writer = None
    for name, spec, bits in cases():
        path = folder / (name + ".json")
        k = spec["k"]
        raw = spec["types"]
        n = sum(t[2] for t in raw)
        tuned(spec, bits)
        item = {"k": k, "q": n // k, "quadratics": raw}
        if build and not path.exists():
            from triangle import solve

            proof = solve(item, 64)
            verify_triangle(item, proof, bits=64, exact=True)
            save(proof, path)
        result = verify_triangle(item, read(path), bits=64, exact=True)
        best = [s["counts"] for s in result["rows"] for _ in range(s["times"])]
        doc = propose(spec)
        balanced = doc["balanced"]
        # Check five assignments using two calls that each enclose three schedules.
        main = verify(doc, spec)
        extra = verify(dict(doc, balanced=best, opposite=rates(spec)), spec)
        compare(result, extra)
        m = raw[1][-1]
        l = raw[2][-1] if len(raw) > 2 else 0
        row = {
            "case": name,
            "k": k,
            "n": n,
            "m": m,
            "l": l,
            "bits": bits,
            "reader_norms": result["row_norms"],
            "pair": "",
            "forecast": "",
            "same": int(sorted(best) == sorted(balanced)),
        }
        if k == 2:
            u = 2 * best[0][1] - m
            v = 2 * best[0][2] - l if l else 0
            if v < 0 or (v == 0 and u < 0):
                u, v = -u, -v
            row["pair"] = f"{u} {v}"
            if name.startswith("pell"):
                row["forecast"] = int((u, v) in forecasts(n, m, l))
        for tag, cost in (
            ("optimal", extra["balanced"]),
            ("balanced", main["balanced"]),
            ("rates", extra["opposite"]),
            ("cyclic", main["cyclic"]),
            ("opposite", main["opposite"]),
        ):
            row[tag + "_lo"], row[tag + "_hi"] = cost["K"]
            row[tag + "_trials_lo"], row[tag + "_trials_hi"] = cost["trials"]
        require(
            Q(row["optimal_lo"])
            <= min(
                Q(row[t + "_hi"]) for t in ("balanced", "rates", "cyclic", "opposite")
            ),
            "optimum",
        )
        if not writer:
            writer = DictWriter(buf, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(
            name,
            row["pair"],
            row["forecast"],
            row["optimal_hi"],
            row["balanced_hi"],
            row["rates_hi"],
            flush=True,
        )
    table = folder / "certified.csv"
    if build and not table.exists():
        table.write_bytes(buf.getvalue().encode())
    require(table.read_bytes() == buf.getvalue().encode(), "benchmark drift")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--build", action="store_true")
    opt = p.parse_args()
    run(opt.folder, opt.build)
