#!/usr/bin/env python3
"""Exact verification for the projected-square comparison.

Use Python 3.10 or later with assertions enabled. This program checks the
additional calculation against the differentiated table of the shifted
Gram proof. The earlier full multiplication and elimination have their
own independent programs in ../expanded.
"""

import argparse
import gzip
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
P = HERE.parents[1]
CERT = P / "certificate"
INC = run_path(str(CERT / "increments/check.py"))
WORD = INC["V"]
CORE = INC["C"]
TABLE = run_path(str(CERT / "expanded/tables.py"))
D, E, M = INC["D"], INC["E"], INC["M"]
J = 1296
SCALE = J * M
KAPPA = INC["K"]
PREVIOUS = json.loads((P / "checks/interval-increments.json").read_text())
SPLITS = (Q(7, 32), Q(1, 4))
ELL = 4 * Q(PREVIOUS["trial_score"])
H = Q(1)
CUT = Q("0.57488966817958473")
DIGEST = "5c1678cc321c1249f38cb9cd317bea6b6b362105ab4c079e42f1cb8cde66e3c9"
DIGESTS = [
    "6ce3ab5228c84e16207fbf65b82125a153e11a43b2e1e018cf5ad6b6586f97a5",
    "65f49ddd6fa6353043225785034db6f020ef152297d8aaedcda9bd27c6dadb14",
]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def table():
    """The compact JSON can be read without decoding the long matrices."""
    source = CERT / "expanded/factors.json.gz"
    dig = hashlib.sha256()
    with source.open("rb") as stream:
        for buf in iter(lambda: stream.read(262144), b""):
            dig.update(buf)
    require(dig.hexdigest() == INC["PREVIOUS"]["HASHES"]["factors"], "factor file")
    mark = b'"centers":'
    data = b""
    with gzip.open(source, "rb") as stream:
        while mark not in data:
            chunk = stream.read(262144)
            require(chunk, "projected terms missing")
            data = data[-len(mark):] + chunk
        data = data.split(mark, 1)[1] + stream.read(1_500_000)
    factors = json.JSONDecoder().raw_decode(data.decode("ascii"))[0]
    require(len(factors) == 38, "number of projected blocks")
    return factors


def distinct(xs, n):
    return all(type(x) is int and 0 <= x < n for x in xs) and len(set(xs)) == len(xs)


def group_size(spec):
    return (len(WORD["stabilizer"](spec[4] // 4, spec[5] // 4))
            * len(WORD["stabilizer"](spec[4] % 4, spec[5] % 4)))


def center_contribution(data, centers):
    """Subtract the modified square from its original, at common scale.

    'middle' includes a factor 4. The multiplier 1440 is divisible by all
    10 times stabilizer orders used here and makes the new factors integral.
    """
    out = Counter()
    units = 1440
    require(distinct(data["ids"], len(centers)), "projected indices")
    for i, chosen, alpha in zip(data["ids"], data["rows"], data["alpha"], strict=True):
        spec, rows, factor = centers[i]
        g = group_size(spec)
        require(distinct(chosen, len(rows)), "row indices")
        require(units % (10 * g) == 0, "stabilizer scale")
        old = [[units * f for f in row] for row in factor]
        new = [row[:] for row in old]
        for j, t in zip(chosen, alpha, strict=True):
            require(all(type(x) is int for x in t), "row corrections")
            new[j] = [u - a * (units // (10 * g)) for u, a in zip(old[j], t, strict=True)]
        delta = Counter()
        second = Counter()
        WORD["middle"](delta, [spec, rows, old])
        WORD["middle"](second, [spec, rows, new])
        delta.subtract(second)
        for key, value in delta.items():
            coef, rem = divmod(SCALE * value, 4 * units**2 * 10**22)
            require(rem == 0, "nonintegral coefficient")
            out[key] += coef
    return out


def original():
    """Recompute the signed coefficients used in the accepted-input paper."""
    step = json.loads(INC["pinned"](CERT / "increments/steps.json.gz", INC["DIGEST"]))
    base = INC["fetch"]()
    old, slope = INC["expand"](step, base)
    upper, _ = INC["finish"](old, slope, step["gap"])
    require(upper == Q(PREVIOUS["upper"]) and 4 * upper < ELL, "old upper bound")
    require(ELL * E == KAPPA - step["gap"], "old trial value")
    return step, base[0], base[3], old


def equations(data, step):
    rules = list(step["eq"])
    require(len(rules) == len(data["beta"]), "number of equations")
    require(all(type(t) is int for t in data["beta"]), "integer multipliers")
    return [(rule, t) for (rule, _), t in zip(rules, data["beta"], strict=True)]


def affine(data, old, centers):
    """Return vectors A and B for the form A + E (lambda - ell) B."""
    step, joint, projection, raw = old
    extra = center_contribution(data, centers)
    more = Counter()
    INC["extra"](more, data["factors"], joint, step["rows"])
    eq = equations(data, step)
    INC["vlin"](more, {"eq": eq, "linear": [0] * 5}, KAPPA - step["gap"])
    # Restore the previously subtracted coefficient of a/4 - e.
    linear = step["linear"][2]
    more[INC["A0"]] += linear * (M // (4 * E))
    more[INC["END"]] -= linear * (M // E)
    base = Counter(extra)
    for part in (more, raw):
        for key, value in part.items():
            base[key] += J * value

    rate = Counter()
    # Shift every signed trial to lambda. The same old equation may occur
    # in both lists, and a reversal leaves its real coefficient unchanged.
    for key, _, w in projection["eigen"]:
        rate[CORE["checked_key"](key)] += J * 64 * 10**10 * w
    for rule, y in step["eq"] + eq:
        if rule[0] == "trial":
            rate[CORE["checked_key"](rule[1])] -= J * 16 * 10**10 * y
    return tuple({k: x for k, x in group.items() if x} for group in (base, rate))


def coeffs(aff, lam):
    base, rate = aff
    delta = E * (lam - ELL)
    n, den = delta.numerator, delta.denominator
    result = Counter({k: v * den for k, v in base.items()})
    for key, value in rate.items():
        result[key] += value * n
    diag, fees, _ = INC["totals"](result)
    return [Q(c, den * SCALE) for c in diag + fees]


def costs(lam, coef, a, h=H):
    """Residual at a corner of the parameter rectangle. It must be negative."""
    require(h > 0 and SPLITS[0] <= a <= SPLITS[1], "positive tangent and mass")
    b = Q(1, 2) - a
    W = (a, (h * a + b / h) / 4, a / 4, b, b / 2)
    dot = INC["dot"]
    upper = (dot(TABLE["DIAGONAL"], (a, b)) + dot(TABLE["PRIMARY"], W)) / D**4
    lower = dot(coef[:2], (a, b)) - dot(coef[2:], W)
    return upper - lam - 4 * lower / 10**8


def corners(aff, cut, h=H):
    require(Q(2299558, 10**6) < 4 * cut < ELL, "band")
    rows = []
    for lam in (4 * cut, ELL):
        co = coeffs(aff, lam)
        for a in SPLITS:
            rows.append(costs(lam, co, a, h))
    return rows

def printed(rows, cut, signs):
    """Verify the rounded scalar table and every printed negative margin."""
    require(H == 1, "tangent used in the short table")
    bounds = (
        (459911734620910363041, 459911734466425196451),
        (459911734585534809403, 459911735090936755749),
    )
    margins = (Q("-4.8e-11"), Q("-2.0e-17"), Q("-2.7e-7"), Q("-2.7e-7"))
    unit = 10**20
    for j, lam in enumerate((4 * cut, ELL)):
        row = rows[j]
        base = TABLE["DIAGONAL"] + TABLE["PRIMARY"]
        u = [Q(v, D**4) + (-1 if i < 2 else 1) * 4 * row[i] / 10**8
             for i, v in enumerate(base)]
        left = u[0] + u[2] + (u[3] + u[4]) / 4
        right = u[1] + u[5] + u[3] / 4 + u[6] / 2
        for value, shown in zip((left, right), bounds[j], strict=True):
            require(shown - 1 < unit * value <= shown, "rounded coefficients")
        for k, a in enumerate(SPLITS):
            b = Q(1, 2) - a
            exact = a * left + b * right - lam
            rounded = (a * bounds[j][0] + b * bounds[j][1]) / unit - lam
            i = 2 * j + k
            require(exact == signs[i] <= rounded < margins[i], "printed residuals")


def summarize(aff, cut, targets=()):
    digests = [INC["digest"](group) for group in aff]
    require(digests == DIGESTS, "signed expansion")
    signs = corners(aff, cut)
    require(max(signs) < 0, "a nonnegative corner")
    require(4 * cut < 4 * Q(PREVIOUS["upper"]) < ELL, "previous interval")
    require(aff[1].keys() <= aff[0].keys(), "slope support")
    printed([coeffs(aff, z) for z in (4 * cut, ELL)], cut, signs)
    lower, higher = map(Q, PREVIOUS["strategy_open_interval"])
    cubic = run_path(str(P / "checks/strategies.py"))["cubic"]
    doc = INC["PREVIOUS"]["INTERVAL"]["receipt"](
        lower, higher, cut, cubic, targets, strict=True
    )
    # Include both complete groups of seven numbers used by Lean.
    prices = []
    for lam in (4 * cut, ELL):
        den = SCALE * (E * (lam - ELL)).denominator
        row = [c * den for c in coeffs(aff, lam)]
        require(all(c.denominator == 1 for c in row), "denominators")
        prices.append({"lambda": str(lam), "scale": den, "integers": list(map(int, row))})
    doc.update(
        model="Unrestricted and commuting two-copy quantum cloning",
        status="Strict bound using the differentiated shifted-square table",
        previous_upper=PREVIOUS["upper"],
        improvement=str(Q(PREVIOUS["upper"]) - cut),
        input_sha256=INC["PREVIOUS"]["HASHES"],
        steps_sha256=INC["DIGEST"],
        correction_sha256=DIGEST,
        coefficient_sha256=digests,
        terms=[len(group) for group in aff],
        center=str(ELL),
        end_masses=[str(x) for x in SPLITS],
        corner_residuals=list(map(str, signs)),
        tables=prices,
    )
    return doc


def load_data():
    doc = json.loads(INC["pinned"](HERE / "factors.json.gz", DIGEST))
    require(set(doc) == {"ids", "rows", "alpha", "beta", "factors"}, "data fields")
    return doc


def result(targets=(), logs=None):
    require(__debug__, "run with assertions enabled")
    if logs is not None:
        for path, finite in zip(logs, (False, True), strict=True):
            TABLE["transcript"](path, finite)
    data = load_data()
    aff = affine(data, original(), table())
    return summarize(aff, CUT, targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs=2, metavar=("PRIMARY", "FINITE"))
    parser.add_argument("--threshold", action="append", default=[],
                        type=INC["PREVIOUS"]["INTERVAL"]["threshold"])
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    doc = result(args.threshold, args.logs)
    if args.json:
        print(json.dumps(doc, indent=2, sort_keys=True))
        return
    print(doc["status"])
    print("Coefficient counts (constant, linear)", *doc["terms"])
    print("Four strictly negative residuals", *doc["corner_residuals"], sep="\n")
    print("Winning probability strictly below", doc["upper_rounded_up"])
    print("Distance to the strategy between", *doc["gap_outward_decimal"])
    for row in doc["comparisons"]:
        print(row["threshold"], row["value"])


if __name__ == "__main__":
    main()
