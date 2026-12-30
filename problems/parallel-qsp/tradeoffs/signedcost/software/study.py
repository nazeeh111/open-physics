"""Verify the included suite, generate it in a new directory or resume it.

Resume first validates every existing file. Use only one writer per directory.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from pathlib import Path

import verify


def add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            c[i] += x
    return c


def product(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def cheb(k, a=F(1), b=F(0)):
    prev, cur = [F(1)], [b, a]
    for _ in range(1, k):
        prev, cur = cur, add(product([2 * b, 2 * a], cur), [-x for x in prev])
    return cur


def request(k, name, error):
    if name == "power":
        r = [F(comb(2 * k, j), 4**k) for j in range(2 * k + 1)]
    elif name == "window":
        peak = F(k - 2, k) ** (k - 2) * F(2, k) ** 2
        r = [F(0)] * (2 * k - 4) + [1 / peak, F(0), -2 / peak, F(0), 1 / peak]
    else:
        if name == "shift":
            p = cheb(k, F(4, 5), F(1, 5))
        elif name == "tilt":
            p = product(cheb(k - 1), [F(1, 3), F(2, 3)])
        elif name == "cheb":
            p = cheb(k)
        else:
            raise ValueError("unknown family")
        r = product(p, p)
    return {"coefficients": list(map(str, r)), "error": error}


def suite():
    rows = {}
    for name, error, widths in [
        ("cheb", "0", (2, 3, 4, 5, 8, 16, 32, 64)),
        ("cheb", "1/5", (3, 5, 8, 16)),
        ("cheb", "1/2", (3,)),
        ("cheb", "1", (4,)),
        ("power", "0", (2, 4, 8, 16)),
        ("shift", "0", (3, 5, 8, 12, 16)),
        ("shift", "1/5", (8,)),
        ("tilt", "0", (2, 3, 4, 8, 16)),
        ("window", "0", (4, 8, 16, 32)),
    ]:
        for k in widths:
            suffix = {"0": "", "1/5": "-fifth", "1/2": "-half", "1": "-one"}[error]
            rows[f"{name}-{k:02}{suffix}.json"] = request(k, name, error)
    return rows


def exacts(name, data):
    k, error = data["width"], data["error"]
    exact = None
    if name.startswith(("cheb-", "window-")):
        if name.startswith("cheb-"):
            exact = data["worst"]
        else:
            exact = 4 / (F(k - 2, k) ** (k - 2) * F(2, k) ** 2)
        verify.need(
            data["band_full"] == exact == data["upper"], "missed exact even cost"
        )
    elif name.startswith("tilt-"):
        # Evaluate T_{k-1}(i) by the recurrence T_j(i) = i^j h_j.
        p, q = 1, 1
        for _ in range(2, k):
            p, q = q, 2 * q + p
        exact = q * q
        verify.need(data["exact_full"] <= exact <= data["upper"], "tilt cost")
        verify.need(data["upper"] <= exact * (1 + verify.GAP), "tilt weight")
    elif name == "power-02.json":
        lo, hi = data["lower"], data["upper"]
        verify.need(
            lo > F(1, 2) and (4 * lo - 2) ** 2 <= 5 <= (4 * hi - 2) ** 2,
            "two-slot power calculation",
        )
    verify.need(F(0) <= error <= F(1), "error")


def polarization(req):
    p = list(map(F, req["coefficients"]))
    error = F(req["error"])
    if 2 * error >= 1:
        return 1 - error
    return error + (1 - 2 * error) * sum(abs(x) * (1 + j % 2) for j, x in enumerate(p))


def summary(rows, results):
    csv = [
        (
            "case,width,error,terms,restricted_lower,restricted_upper,"
            "polarization,full_response_lower,full_band_lower,worst_band"
        )
    ]
    for name, request_data in rows.items():
        r = results[name]
        fmt = verify.display
        csv.append(
            ",".join(
                map(
                    str,
                    [
                        name,
                        r["width"],
                        r["error"],
                        r["terms"],
                        fmt(r["lower"]),
                        fmt(r["upper"], True),
                        fmt(polarization(request_data), True),
                        fmt(r["exact_full"]),
                        fmt(r["band_full"]),
                        fmt(r["worst"], True),
                    ],
                )
            )
        )
    return ("\n".join(csv) + "\n").encode("ascii")


def run(folder, rows, mode):
    folder = Path(folder)
    csv = folder / "summary.csv"
    if mode == "generate":
        folder.mkdir()
    verify.need(folder.is_dir() and not folder.is_symlink(), "expected a directory")
    found = {}
    for path in folder.iterdir():
        verify.need(path.is_file() and not path.is_symlink(), "unexpected path")
        if path == csv:
            continue
        verify.need(path.name in rows, "unexpected file")
        data = verify.read(path)
        result = verify.check(data, rows[path.name])
        exacts(path.name, result)
        found[path.name] = result
    absent = [key for key in rows if key not in found]
    if mode == "verify":
        verify.need(not absent and csv.is_file(), "incomplete suite")
    if absent:
        import solve
    delayed = {}
    for name in absent:
        doc = solve.create(rows[name])
        result = verify.check(doc, rows[name])
        exacts(name, result)
        found[name] = result
        if csv.exists():
            delayed[name] = doc
        else:
            solve.save(folder / name, doc)
            print("Created", name, flush=True)
    table = summary(rows, found)
    if csv.exists():
        verify.need(csv.read_bytes() == table, "wrong summary")
    else:
        with csv.open("xb") as out:
            out.write(table)
    for name, doc in delayed.items():
        solve.save(folder / name, doc)
        print("Restored", name, flush=True)
    verify.need(csv.read_bytes() == table, "summary readback failed")
    print("Verified", len(found), "certificates and the comparison table.")
    return found


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory")
    options = parser.add_mutually_exclusive_group()
    for option in ("generate", "resume"):
        options.add_argument("--" + option, action="store_true")
    args = parser.parse_args()
    mode = "generate" if args.generate else ("resume" if args.resume else "verify")
    try:
        run(args.directory, suite(), mode)
    except (ValueError, ArithmeticError, OSError, RecursionError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
