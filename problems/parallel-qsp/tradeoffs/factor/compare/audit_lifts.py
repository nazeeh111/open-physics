"""Recheck every saved row and recompute the comparison without a solver."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from subprocess import run as process
from sys import executable, modules

from shared import (
    HERE,
    PARAMS,
    PROJECT,
    cases,
    lc,
    mate,
    need,
    orientation,
    same,
    sites,
)

# isort: split
from lift_bench import heat_cost
from polish_check import verify as portable
from polish_study import table


def overlap(a, b):
    need(max(a[0], b[0]) <= min(a[1], b[1]), "disjoint brackets for the same quantity")


def incumbent(z, proof):
    """Use the actual three peak certificates to price the chosen row.

    The main lift report's lower bound concerns the global optimum. It is
    not a lower witness for the selected cost when a tight one is needed.
    """
    row = proof["row"]
    rows = [tuple(c for _, _, c in z), row, mate(z, row)]
    prices = []
    for counts, (x, b, _) in zip(rows, proof["peaks"], strict=True):
        val = lc.product(lc.values(z, F(x)), counts)
        prices.append((val, val if b < 0 else val * (1 + F(1, 1 << b))))
    full, a, b = prices
    return max(F(1), a[0] * b[0] / full[1]), a[1] * b[1] / full[0]


def endpoint(z, row):
    def value(c):
        return max(lc.product(lc.values(z, F(x)), c) for x in (-1, 1))

    need(all(2 * a * a <= 1 for a, _, _ in z), "outside the endpoint strip")
    return value(row) * value(mate(z, row)) / value([c for _, _, c in z])


def status(z, row, proof, verdict):
    if same(z, row, proof["row"]):
        return "same"
    if all(2 * a * a <= 1 for a, _, _ in z):
        a, b = endpoint(z, row), endpoint(z, proof["row"])
        need(not verdict["optimal"] or a >= b, "contradicts exact certificate")
        if a == b:
            return "tie"
        return "polish" if a < b else "lift"
    return "different"


def auxiliary(name, doc, raw, z, row, chosen, base, lv, price, bits):
    if name.startswith("heat-"):
        ds = name.rsplit("-", 1)[1]
        heat = heat_cost(doc, base, name, int(ds))
        need(heat["trial_rule"] == lv["trials"], "different heat rule")
    if name in ("discrepancy", "repeated", "balanced-6"):
        # A separate interpreter avoids an unrelated verify.py on factor's path.
        path = PROJECT / "profiles"
        proof = path / (name + ".json")
        if name == "balanced-6":
            path = HERE / "records"
            proof = path / "balanced-6.profile.json"
        need(lc.read(path / (name + ".types.json")) == doc["types"], "profile inputs changed")
        old = lc.read(proof)
        need(list(row) in old["allocation"], "different profile rows")
        proc = process(
            [
                executable,
                "-BSO",
                "profiles_check.py",
                str(path / (name + ".types.json")),
                str(proof),
                "--threads",
                "2",
                "--gap",
                "24",
                "--winner",
            ],
            cwd=PROJECT / "software",
            check=False,
            capture_output=True,
            text=True,
        )
        need(proc.returncode == 0, "profile audit failed: " + proc.stderr[-500:])
    if name.startswith(("skew-", "odd-")):
        m = int(name.split("-")[1])
        exact = (1 + F(1, 8 * m)) ** (2 * (m - 2))
        new = raw["adapted"]
        out = lc.verify(doc, new, exact=True)
        need(out["hi"] == out["lo"] == exact, "skew price")
        need(new["rounds"] == 0 and same(z, row, new["row"]), "missing transfer")
        need(not lv["optimal"] and lv["lo"] == 1 and price[0] > exact, "skew control")
        overlap(chosen, (exact, exact))
    if name.startswith("lattice-"):
        out = lc.verify(doc, raw["adapted"])
        need(out["lo"] == lv["lo"] == 1, "unexpected lattice cut")
        r = F(9, 8)
        c = int(name.split("-")[1])
        sharp = [(c - 1) // 2 + int(i in (0, 3, 4)) for i in range(6)]
        need(sum(sharp) == 3 * c and endpoint(z, sharp) == r * r, "lattice upper bound")
        need(endpoint(z, row) == r * r, "lattice row differs from the parity optimum")
    if name.startswith("near-"):
        target = F(10**20 + 1, 10**20 - 1)
        need(endpoint(z, row) == (target**2 if bits == 32 else 1), "near tie")
        need(lv["hi"] == 1, "near lift")
    if name == "purity":
        from polish_cases import gaussian, purity

        need(gaussian(purity()) == (F("8.6371"), F(2193, 500000)), "Gaussian bias")
        # The input came from the specified public purity fixture. Compare
        # the ordered quadratics too, so a changed fixture cannot pass.
        expected = tuple((F(a), F(b) ** 2, c) for a, b, c in purity()["sites"])
        need(expected == z, "different Gaussian")
        for plan in (row, base["row"]):
            need(plan[::2] == plan[1::2], "broken reflection pair")
        need(chosen == (1, 1) and price[0] == 1, "unit check")
    if name == "balanced-6":
        cold, warm = raw["cold"], raw["warm"]
        a, b = lc.verify(doc, cold), lc.verify(doc, warm)
        need(cold["rounds"] == warm["rounds"] == 8, "different branch budget")
        need(a["lo"] < b["lo"] <= b["hi"] < a["hi"], "no bracket improvement")
        need(same(z, row, warm["row"]), "row was not retained")
        overlap(chosen, incumbent(z, warm))


def check(name, doc, bits, theta, path, raw):
    z, data, pool = sites(doc)
    extras = {"cold", "warm"} if name == "balanced-6" else set()
    if name.startswith(("skew-", "odd-", "lattice-")):
        extras.add("adapted")
    need(set(raw) == extras | ({"polish"} if path else {"polish", "lift"}), "proof fields")
    p = portable(data, pool, raw["polish"], bits, PARAMS)
    need(not p["pending"], "unfinished polish")
    row = orientation(z, raw["polish"]["slots"])
    base = lc.read(path.with_suffix(".proof.json")) if path else raw["lift"]
    need(base["bits"] == bits and F(base["geometry"]["theta"]) == theta, "lift settings")
    need(path or base["rounds"] == 0, "unexpected initial bisection")
    lv = lc.verify(doc, base, exact=bool(path))
    price = incumbent(z, base)
    need(price[1] == lv["hi"], "incorrect lift upper bound")
    chosen = tuple(map(F, p["chosen"]["K2"]))
    if path:
        need(same(z, row, base["row"]), "row differs from archived lift optimum")
    need(lv["lo"] <= chosen[1], "incompatible lower bound")
    if same(z, row, base["row"]):
        overlap(chosen, price)
    if p["exact_choice"]:
        need(price[1] >= chosen[0], "incompatible exact polish")
    if all(2 * a * a <= 1 for a, _, _ in z):
        for r, band in [(row, chosen), (base["row"], price)]:
            actual = endpoint(z, r)
            overlap((actual, actual), band)
    auxiliary(name, doc, raw, z, row, chosen, base, lv, price, bits)
    relation = status(z, row, base, lv)
    if relation == "different":
        if price[1] < chosen[0]:
            relation = "lift"
        elif chosen[1] < price[0]:
            relation = "polish"
        elif name == "purity":
            relation = "tie"
    extra = ""
    if "adapted" in raw:
        alt = lc.verify(doc, raw["adapted"])
        extra = "quota exact" if alt["optimal"] else "quota interval"
    if name in ("discrepancy", "repeated"):
        extra = "profile exact"
    if name == "balanced-6":
        extra = "8 steps each"
    if name == "purity":
        extra = "both unit"
    return {
        "case": name,
        "n": sum(t[-1] for t in z),
        "bits": bits,
        "polish_K_lo": p["chosen"]["K"][0],
        "polish_K_hi": p["chosen"]["K"][1],
        "polish_exact": int(p["exact_choice"]),
        "lift_K_lo": lc.decimal(price[0], root=True, digits=14),
        "lift_K_hi": lc.decimal(price[1], True, True, digits=14),
        "lift_exact": int(lv["optimal"]),
        "lift_steps": base["rounds"],
        "comparison": relation,
        "polish_rule": ceil(73780 * chosen[1] ** 2),
        "lift_rule": lv["trials"],
        "extra": extra,
    }


def branches(folder):
    name, doc, *_ = next(c for c in cases() if c[0] == "balanced-6")
    raw = lc.read(folder / (name + ".json"))
    result = []
    for field in ("lift", "cold", "warm"):
        claim = raw[field]
        v = lc.verify(doc, claim)
        result.append(
            {
                "run": field,
                "steps": claim["rounds"],
                "leaves": v["leaves"],
                "minimum_K_lo": lc.decimal(v["lo"], root=True),
                "minimum_K_hi": lc.decimal(v["hi"], True, True),
                "upper_trials": v["trials"],
            }
        )
    return table(result)


def run(folder):
    rows = []
    for case in cases():
        name = case[0]
        result = check(*case, lc.read(folder / (name + ".json")))
        rows.append(result)
        print(name, result["comparison"], result["extra"], flush=True)
    need(not {"lift_split", "polish_search"}.intersection(modules), "solver imported")
    return table(rows)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=HERE / "records")
    ap.add_argument("--export", type=Path, help="new folder for both CSV tables")
    args = ap.parse_args()
    rows = run(args.root)
    if args.export:
        args.export.mkdir()
    for name, data in [("results.csv", rows), ("branches.csv", branches(args.root))]:
        if args.export:
            (args.export / name).write_bytes(data)
        else:
            need((HERE / name).read_bytes() == data, "recorded values differ: " + name)
    print("Verified all comparisons with both readers.")
