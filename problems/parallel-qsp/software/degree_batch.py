"""Recheck or regenerate the prescribed-degree and angular benchmark tables."""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from math import ceil
from pathlib import Path

from cheb_power_batch import decimal
from cheb_power_check import trials
from degree_check import check, parameters
from load_check import check as load_check
from odd_words import lp, value
from verify import read, require

NOMINAL = [(m, p, 1) for m in range(3, 16, 2) for p in (1, 3, 5, 7, 15, 1000001)]
LARGE = [(m, 1000001, 1) for m in range(17, 42, 2)]
REPEATED = [
    (m, p, 0)
    for m, p in [(4, 15), (4, 17), (8, 127), (10, 1000001), (12, 1001), (12, 746497)]
]
UNEVEN = [(m, p, 2) for m in (4, 8, 12, 16) for p in (2, 100, 1000000, 1000001)]
UNEVEN += [(m, 101, 3) for m in (7, 9, 13, 17, 21)]
HUGE = [(m, 10**22 + 1, 1) for m in (11, 19, 23)]
SWITCH = [
    (9, p, 1)
    for p in (
        101,
        501,
        1001,
        2001,
        2981,
        2983,
        2985,
        2987,
        3001,
        4001,
        5001,
        6001,
        7001,
        8001,
        9001,
        10001,
    )
]
SWITCH += [(11, p, 1) for p in (13, 17, 19, 21, 23, 25, 27, 29, 31, 51, 101, 501)]
DIRECT = sorted(NOMINAL + REPEATED + UNEVEN + HUGE + SWITCH) + LARGE

LOADS = [
    [9, 1, [3, 6]],
    [9, 3, [3, 24]],
    [9, 1001, [3, 9006]],
    [10, 1, [5, 5]],
    [12, 1, [4, 4, 4]],
    [12, 1, [3, 3, 3, 3]],
    [12, 2, [3, 5, 7, 9]],
    [17, 5, [1, 3, 25, 56]],
    [21, 1, [1, 20]],
    [21, 5, [1, 104]],
    [21, 1001, [1, 21020]],
    [24, 7, [42] * 4],
    [32, 3, [17, 19, 21, 39]],
    [33, 1001, [11, 33022]],
    [41, 1, [2, 39]],
    [45, 11, [4, 491]],
    [53, 1, [1, 2, 5, 10, 17, 18]],
    [63, 3, [21] * 9],
    [17, 10**12 + 1, [1, 10**12, 16 * 10**12 + 16]],
]


def paths(folder, name, spec, build):
    a = folder / f"{name}.json"
    b = folder / f"{name}.proof.json"
    if build and not a.exists():
        from solve import save

        save(spec, a)
    require(read(a) == spec and str(read(a)) == str(spec), "benchmark input differs")
    return b


def signed_runs(folder, m, p, d):
    if d > 1:
        return ""
    if p == 3:
        return lp(folder / "pricing", m, p)["runs"]
    if p >= 15:
        # The exact price stays strictly above one and cannot increase
        # when adding one letter of size m to each bin.
        require(ceil(73780 * value(3, 15) ** 2) == 73781, "signed ceiling")
        return 73781
    return ceil(73780 * value(m, p) ** 2)


def direct_row(folder, m, p, d, build):
    spec = [m, p, d]
    name = f"{m}-{p}-{d}"
    dst = paths(folder / "direct", name, spec, build)
    if build and (not dst.exists() or read(dst)["stage"] == "open"):
        from degree import run

        while run(spec, dst, resume=dst.exists(), nodes=100000)["stage"] == "open":
            print("saved", name, read(dst)["tested"], flush=True)
    doc = read(dst)
    require(parameters(doc["input"]) == (m, p, d), "input mismatch")
    result = check(doc, spec)
    lo, hi = result["bounds"]
    n = trials(lo)
    require(trials(hi) == n and result["winner"], "unresolved result")
    top = (m * p + d) // 2
    best = doc["best"]
    charge = 1 if best == best[::-1] else 2
    return {
        "id": name,
        "order": m,
        "power": p,
        "difference": d,
        "degree_F": top,
        "degree_G": m * p - top,
        "max_difference": max(map(abs, best)),
        "branches": result["branches"],
        "leaves": result["leaves"],
        "extra": result["cuts"],
        "K_lo": decimal(lo, False),
        "K_hi": decimal(hi, True),
        "runs": n,
        "copies": 2 * n,
        "depth": charge * top,
        "walk_queries": charge * m * p * n,
        "signed_nominal_runs": signed_runs(folder, m, p, d),
        "bytes": dst.stat().st_size,
    }


def load_row(folder, spec, build):
    m, p, loads = spec
    name = f"{m}-{p}-" + "-".join(map(str, loads))
    dst = paths(folder / "loads", name, spec, build)
    if build and not dst.exists():
        from angular_loads import certificate
        from solve import save

        doc = certificate(spec)
        load_check(doc, spec)
        save(doc, dst)
    doc = read(dst)
    lo, hi = load_check(doc, spec)
    exact = len(loads) == 2 and m % min(loads) == 0 and (m // min(loads)) % 2 == 1
    if exact:
        # The selected smaller factor must be T_l up to a constant.
        q = m // min(loads)
        use = doc["counts"][loads.index(min(loads))]
        require(use == [int(j % q == q // 2) for j in range(m)], "special split")
    return {
        "id": name,
        "order": m,
        "power": p,
        "threads": len(loads),
        "degrees": " ".join(map(str, loads)),
        "K_lo": decimal(lo, False),
        "K_hi": decimal(hi, True),
        "scope": "composition optimum" if exact else "feasible",
    }


def replay(folder, kind, build=False):
    if build:
        (folder / kind).mkdir(exist_ok=True, parents=True)
    data = StringIO()
    for j, case in enumerate(DIRECT if kind == "direct" else LOADS):
        row = (
            direct_row(folder, *case, build)
            if kind == "direct"
            else load_row(folder, case, build)
        )
        if j == 0:
            writer = DictWriter(data, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(row["id"], row["K_lo"], row["K_hi"], row.get("branches", ""), flush=True)
    raw = data.getvalue().encode()
    dst = folder / kind / "certified.csv"
    if build and not dst.exists():
        dst.write_bytes(raw)
    require(dst.read_bytes() == raw, "benchmark table differs")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--build", action="store_true")
    parser.add_argument("--kind", choices=["direct", "loads", "both"], default="both")
    args = parser.parse_args()
    for kind in ["loads", "direct"] if args.kind == "both" else [args.kind]:
        replay(args.folder, kind, args.build)
