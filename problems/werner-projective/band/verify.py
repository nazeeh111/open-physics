"""Verify the common-latitude bound using Python integers and two C++20 projections."""

import json
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import ascending
import bernstein
import curves
import descending
import gaussian
import grid
import interpolate
import latitude
import odd

ROOT = Path(__file__).resolve().parent
HASH = {
    "all72.json": "86c9fd5ec942430edd3a1fb31c3e6bfe9da70e9bd754bf5ee60f0f580bd19e51",
    "profiles.json": "fdb674c7ede535d2c3d97e87b5f72f1a4300fb7841a2a90a3aa8746ae64403dd",
    "method.json": "dab08e0c951f36211c06bc0f569781211f5da21eece7a8ab8650fa32113fd1f5",
    "mixture.json": "834e2d95aba08799b7d36c77602c1d13f3e4e77a170ec65dde6c3f763d286ce6",
}
OLD = F("0.69198527431773")
NEW_T = F("0.00014924")
MIN_T = F("0.00014923686")
PARTS = ("smoke", "profiles", "filter", "ceiling", "model")
UPPER = F("0.69198527509")
CUTOFF = 80999


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inputs():
    values = {}
    for key, expected in HASH.items():
        raw = (ROOT / key).read_bytes()
        require(sha256(raw).hexdigest() == expected, "digest mismatch for " + key)
        values[key] = json.loads(raw)
    p, q = values["profiles.json"], values["method.json"]
    require(p["K"] == 2048 and p["H"] == 1024, "projection dimensions")
    require(len(p["weights"]) == len(p["heights"]) == 72, "mixture")
    require(all(type(w) is int and w > 0 for w in p["weights"]), "weights")
    require(
        all(
            len(pair) == 2 and all(len(row) == 4096 for row in pair)
            for pair in p["heights"]
        ),
        "sectors",
    )
    require(
        len(q["c"]) == 2048 and all(type(a) is int for a in q["c"]) and q["c"][0] > 0,
        "common table",
    )
    require(len(q["law"]) == 47 and q["p"] == 650000000, "filter")
    a = values["mixture.json"]
    require(
        len(a["weights"]) == 72
        and all(type(u) is int and u >= 0 for u in a["weights"])
        and sum(u > 0 for u in a["weights"]) == 71,
        "new mixture",
    )
    require(
        len(a["c"]) == 2048 and all(type(t) is int for t in a["c"]) and a["c"][0] > 0,
        "reweighted moments",
    )
    q["mixture"] = a
    h = q["high"]
    require(len(h) == 29 and len({n for n, a in h}) == len(h), "dual size")
    require(
        all(
            type(n) is int and type(v) is int and n % 2 and 4095 < n < 24600
            for n, v in h
        ),
        "dual degrees",
    )
    require(
        max(n for n, v in h) == 24469
        and sum(abs(v) for n, v in h) == 149236855228929976,
        "dual support",
    )
    require(
        F(sum(abs(v) for n, v in h), 10**21) < MIN_T < latitude.T == odd.T < NEW_T,
        "dual budget",
    )
    require(
        latitude.ROUND == odd.ROUND
        and gaussian.LOW > 0
        and latitude.S == odd.D == bernstein.D == interpolate.S,
        "scales",
    )
    q["prices"] = prices = values["all72.json"]["y"]
    require(
        len(prices) == p["K"]
        and all(type(u) is int for u in prices)
        and prices[0] == 10**16
        and max(map(abs, prices[1:])) < 10**16,
        "individual law coefficients",
    )
    require(curves.PRICE == grid.D == 10**16, "individual law scale")
    print("Four input files and dimensions verified.", flush=True)
    return p, q


def calculate(mod, exe, p):
    if mod is ascending:
        return mod.moments(exe, p["H"], p["K"], p["heights"])
    return mod.run(exe, p)


def smoke(mod, exe):
    sample = {
        "H": 4,
        "K": 9,
        "weights": [1, 1],
        "heights": [[[0] * 8] * 2, [[8192] * 8, [-8192] * 8]],
    }
    rows = calculate(mod, exe, sample)
    for i, (product, twice) in enumerate(rows[0]):
        known = (4 * i + 3) * F(comb(2 * i, i), 4**i * (2 * i + 2)) ** 2
        require(
            abs(F(product, mod.S**2) - known) < F(1, 10**12) and twice == 2 * product,
            "hemisphere",
        )
    s, e = rows[1][0]
    require(
        abs(F(e + 2 * s, 4 * mod.S**2) - F(27, 64)) < F(1, 10**12), "half-height check"
    )
    print(mod.__name__, "hemisphere and half-height checks passed.", flush=True)


def check_table(p, q, mod, table):
    evaluator = latitude if mod is ascending else odd
    old = evaluator.energy(p, table, mod.S, q["c"])
    require(MIN_T < old[0] <= old[1] < latitude.T, "original omitted energy")
    mix = q["mixture"]
    new = evaluator.energy(
        dict(p, weights=mix["weights"]), table, mod.S, mix["c"], NEW_T
    )
    require(0 < new[0] <= new[1] < NEW_T, "new omitted energy")
    require(
        149236874 <= old[0] * 10**12 and old[1] * 10**12 <= 149236996,
        "printed original energy",
    )
    require(
        149236953 <= new[0] * 10**12 and new[1] * 10**12 <= 149237075,
        "printed new energy",
    )
    return old, new


def compare_tables(p, q, first, second):
    a = check_table(p, q, ascending, first)
    b = check_table(p, q, descending, second)
    for left, right in zip(a, b, strict=True):
        require(
            max(left[0], right[0]) <= min(left[1], right[1]),
            "energy enclosures disagree",
        )
    for c in (0, 1):
        worst = max(
            sum(abs(64 * u[c] - v[c]) for u, v in zip(a, b, strict=True))
            for a, b in zip(first, second, strict=True)
        )
        scale = (1 + c) * descending.S**2
        # Check a directly observed stronger agreement, separately for each pair.
        print(
            ("Cross", "Energy")[c],
            "maximum pair difference in 1e-15, ceiling",
            -(-worst * 10**15 // scale),
        )
        require(F(worst, scale) < F(1, 10**10), "inconsistent projections")


def separate(q, first, second):
    # The two separate-law proofs use different projection tables.
    m = curves.check_all(q["prices"], first, ascending.S)
    n = grid.check_all(q["prices"], second, descending.S)
    require(m[0] == n[0] == 72 * 18 and m[1] == 0, "individual laws")
    require(
        0 < F(691985541, 10**9) - gaussian.LOW < F(265, 10**9), "separate law interval"
    )
    print("Separate latitude laws, both proofs below 0.691985541.")


def profiles(p, q, short):
    with TemporaryDirectory(prefix="werner-band-", ignore_cleanup_errors=True) as tmp:
        tables = []
        for mod in (ascending, descending):
            exe = Path(tmp) / mod.__name__
            mod.build(exe)
            smoke(mod, exe)
            if not short:
                tables.append(calculate(mod, exe, p))
        if not short:
            compare_tables(p, q, *tables)
            separate(q, *tables)


def filter_test(q):
    peak = F(16291575831661, 10**17)
    runs = [
        (q, latitude.T, 69198534054325440, 4185046363, OLD, F(663, 10**10)),
        (
            q["mixture"],
            NEW_T,
            69198534068789300,
            4026283784,
            gaussian.LOW,
            gaussian.LIMIT,
        ),
    ]
    for data, budget, initial, payment, lower, limit in runs:
        first = F(initial, 10**17)
        charge = F(payment, 10**17)
        require(
            first - charge - budget * peak - latitude.ROUND > lower, "printed minimum"
        )
        require(charge + budget * peak + latitude.ROUND < limit, "printed cost")
        for path in (latitude, odd):
            a, r, t, value = path.filter_law(
                q["p"], q["law"], data["c"], CUTOFF, budget
            )
            require(
                a >= first and r <= charge and t <= peak and value > lower,
                "filter margins",
            )
    gaussian.run()


def no_tail(c):
    # The maximum of the truncated guarantee is at dot product 1.
    d = 10**21
    tau = 62 * 10**9
    moment = sum(abs(v) * (2 * j + 1) * (j + 1) for j, v in enumerate(c) if j)
    value = c[0] - sum(map(abs, c[1:]))
    require(
        moment == 585092881731195352959 and value == 691985537731545894439,
        "truncated sums",
    )
    require(1000 * (c[0] - moment - 4095 * 2048 * tau) > 106 * d, "derivative")
    require((value + tau) * 10**10 < 6919855378 * d, "truncation")
    # Recompute the slope by summing coefficients of the derivative in
    # the original Legendre basis from highest to lowest.
    suffix = 0
    total = 0
    for j in range(len(c) - 1, -1, -1):
        if j:
            suffix += abs(c[j])
        total += (4 * j + 1) * suffix
    require(total == moment and c[0] - suffix == value, "derivative recurrence")
    require(F(tau, d) == latitude.ROUND, "truncated charge")
    print("Exact-tail guarantee below 0.6919855378 for every common law.")


def ceiling(q):
    no_tail(q["c"])
    for path in (bernstein, interpolate):
        bound = path.check(q["c"], q["high"])
        require(bound + latitude.ROUND < UPPER, "upper bound on the filter guarantee")
    require(gaussian.LOW - UPPER > F(95, 10**11), "gain from reweighting")
    require(0 < UPPER - OLD < F(8, 10**10), "optimization interval")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--part", choices=PARTS, help="run only this check")
    part = parser.parse_args().part
    p, q = inputs()
    if part in ("smoke", "model"):
        gaussian.run()
    if part in (None, "filter"):
        filter_test(q)
    if part in (None, "ceiling"):
        ceiling(q)
    if part in (None, "profiles", "smoke"):
        profiles(p, q, part == "smoke")
    if part:
        print("Selected part passed", part)
        print("Only the full verification checks all numerical hypotheses.")
    else:
        print("Both checks passed. 0.69198527604950 < v_c and K_G(3) < 1.445117453523.")
        print("Three Gaussian perturbations give a model at 0.691985276049.")
        print("With the old weights the common-law guarantee is below 0.69198527509.")
        print("Locality at 173/250 remains undecided.")


if __name__ == "__main__":
    main()
