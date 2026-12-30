"""Build or replay the trials for the endpoint-group factorization construction."""

from argparse import ArgumentParser
from csv import DictWriter
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path

from countcuts_check import verify as optimum
from packet_prices import convert, decimal, verify
from packet_split import identical, propose
from solve import save
from verify import read, require

# Thread count, bin capacity, left count, right count, number of root types to use at each end.
CASES = [
    (2, 4096, 3, 0, 1),
    (2, 16384, 13, 0, 1),
    (2, 65536, 51, 0, 1),
    (2, 262144, 205, 0, 1),
    (2, 1048576, 819, 0, 1),
    (2, 1048576, 8, 1, 1),
    (2, 1048576, 1024, 1, 1),
    (2, 1048576, 1023, 1, 1),
    (2, 1048576, 1024, 3, 1),
    (2, 10**9, 1000001, 1, 1),
    (2, 10**15, 1000000000000, 3, 1),
    (3, 65536, 13, 4, 1),
    (4, 65536, 42, 5, 1),
    (8, 65536, 256, 3, 1),
    (2, 65536, 33, 8, 8),
    (2, 65536, 33, 8, 33),
    (3, 65536, 33, 13, 12),
    (4, 65536, 33, 13, 12),
    (8, 65536, 153, 39, 16),
]


def tuning(n, m, l, bits=102):
    """Nearly equalize the maxima for roots at -1, 1 and a common centre."""
    with localcontext() as ctx:
        ctx.prec = max(66, bits // 2 + 20)
        h = n - m - l

        def price(a, r, s):
            if r == 0:
                return h * a.ln() + s * D(2).ln()
            b = 2 * h + r * (a + 2) + s * a
            t = 4 * a * r / (b + (b * b - 8 * a * r * n).sqrt())
            return h * (a - t).ln() + r * t.ln() + s * (2 - t).ln()

        lo, hi = 0, 2 ** (bits - 2)
        while hi - lo > 1:
            x = (lo + hi) // 2
            c = D(x) / D(2**bits)
            if price(1 + c, m, l) < price(1 - c, l, m):
                lo = x
            else:
                hi = x
        return Q(hi, 2**bits)


def instance(k, b, m, l, d):
    n = k * b
    c = tuning(n, m, l)
    types = [[str(c), 0, n - m - l]]
    for count, sign in ((m, -1), (l, 1)):
        if not count:
            continue
        if d == 1:
            types.append([sign, 0, count])
            continue
        r = min(d, count)
        for i in range(r):
            v = Q(count, 256 * n * r)
            dx = (2 * i + 1 - r) * v
            dy = (i + 1) * v
            types.append([str(sign + dx), str(dy * dy), (count + i) // r])
    return {"k": k, "types": types}


def stem(p):
    return "-".join(map(str, p))


def main(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    buf = StringIO()
    for i, params in enumerate(CASES):
        k, b, m, l, d = params
        root = folder / stem(params)
        spec = instance(*params)
        file = root.with_suffix(".json")
        source = root.with_suffix(".types.json")
        if build and not source.exists():
            save(spec, source)
        stored = read(source)
        require(identical(stored, spec), "case parameters changed")
        doc = propose(spec)
        if build and not file.exists():
            save(doc, file)
        saved_doc = read(file)
        require(identical(doc, saved_doc), "assignment changed")
        out = verify(saved_doc, stored, check_small=d == 1)
        row = {
            "k": k,
            "cap": b,
            "degree": 2 * b * k,
            "left": m,
            "right": l,
            "types": len(spec["types"]),
        }
        for label in ("balanced", "cyclic", "opposite"):
            t = out[label]
            row[label + "_lo"], row[label + "_hi"] = t["K"]
            row[label + "_trials_lo"], row[label + "_trials_hi"] = t["trials"]
        best = ["", ""]
        mode = ""
        steps = ""
        chosen = ""
        if k == 2 and d == 1:
            key = root.with_suffix(".cuts.json")
            types = spec["types"]
            gap = 42
            if build:
                from countcuts import run, start

                cp = read(key) if key.exists() else start(types, gap)
                run(cp, types, gap, path=key)
            saved = read(key)
            price = optimum(saved, types, gap, complete=True)
            mode = "winner" if price["exact"] else "interval"
            steps = price["actions"]
            a, z = convert(*price["log2_squared"], price["precision"])
            best = [decimal(a), decimal(z, True)]
            u = saved["best"]
            chosen = "same" if u in doc["balanced"] else "different"
            require(
                Q(best[0])
                <= min(Q(row[j + "_hi"]) for j in ("balanced", "cyclic", "opposite")),
                "optimum exceeds schedule",
            )
        row["optimum_lo"], row["optimum_hi"] = best
        row["proof"] = mode
        row["actions"] = steps
        row["compared_to_balanced"] = chosen
        if not i:
            w = DictWriter(buf, list(row), lineterminator="\n")
            w.writeheader()
        w.writerow(row)
        print(
            *params,
            row["balanced_hi"],
            row["cyclic_hi"],
            row["opposite_hi"],
            best[1],
            mode,
            chosen,
            flush=True,
        )
    table = folder / "certified.csv"
    if build and not table.exists():
        table.write_bytes(buf.getvalue().encode())
    require(table.read_bytes() == buf.getvalue().encode(), "price table changed")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--build", action="store_true")
    opts = p.parse_args()
    main(opts.folder, opts.build)
