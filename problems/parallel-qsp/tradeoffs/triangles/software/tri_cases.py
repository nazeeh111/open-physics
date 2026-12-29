"""Compare the three-site solver against exhaustive continuous norm enclosures.

Run python3 -BSO tri_cases.py for the fixed 512 inputs plus eight
repeats with steps=0 then resumed. Only this driver imports the solver and certificate checker.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from json import dumps
from random import Random

from tri_oracle import Oracle, log_interval, require


def inputs(n):
    """Keep the original order of all random draws, including radius choices."""
    rng = Random(62517)
    for i in range(n):
        q = rng.randrange(1, 6)
        k = rng.randrange(2, 6)
        cuts = sorted(rng.sample(range(1, k * q), 2)) if k * q >= 3 else [1]
        sites = [
            [str(Q(x, 4)), str(Q(rng.choice([0, 0, 1, 3]), 5)), z - y]
            for x, y, z in zip(
                rng.sample(range(-6, 7), len(cuts) + 1), [0] + cuts, cuts + [k * q], strict=True
            )
        ]
        p = {"k": k, "q": q, "sites": sites}
        if i % 4 == 0:
            p["quadratics"] = p.pop("sites")
        if i % 3:
            p["radius"] = str(Q(rng.randrange(3, 8), 3))
        yield p, 8 + 40 * (i % 2)


def input_record(problem, bits):
    """Canonical bytes of one input and requested precision, excluding repeats."""
    return (dumps([problem, bits], sort_keys=True, separators=(",", ":")) + "\n").encode()


def check_bound(name, reported, power, squared, bits):
    """Require containment of the whole independent enclosure."""
    lo, hi = log_interval(squared, bits)
    a, b = reported
    require(type(a) is int and type(b) is int, "bad dyadic numerators")
    den = 1 << power
    require(Q(a, den) <= lo <= hi <= Q(b, den), f"{name} misses reference interval")


def check_report(ref, bits, doc, report):
    count = len(ref.sites)
    basis = []
    for x, y in doc["vertices"]:
        row = (x, y, ref.q - x - y)
        require(not any(row[count:]), "mass in a padding column")
        basis.append(row[:count])
    tables = [
        rows
        for rows in combinations_with_replacement(basis, ref.k)
        if tuple(map(sum, zip(*rows, strict=True))) == ref.totals
    ]
    require(len(tables) == 1, "not a unique allocation on the submitted vertices")
    raw = tables[0]
    result = ref.audit(raw)
    require(result["better"] is None, f"cheaper table {result['better']}")
    require(result["exact"], f"unresolved competitors {result['unresolved']}")
    require(report["exact_choice"] and report["complete"], "nonexact report")
    log = report["log_K"]
    power = log["denominator_power"]
    require(type(power) is int and power >= bits, "invalid denominator power")
    checked = []
    for entry in report["rows"]:
        row = tuple(entry["counts"])
        checked.extend([row] * entry["times"])
        check_bound("row", entry["log_norm"], power, ref.costs[row], ref.bits)
    require(Counter(checked) == Counter(raw), "choice and report disagree")
    check_bound("full", report["log_full"], power, ref.full, ref.bits)
    for key in ("chosen", "minimum"):
        check_bound(key, log[key], power, result[key], ref.bits)
        a, b = log[key]
        require(0 <= a <= b <= a + (1 << (power - bits)), "wide ratio report")
    if report["criterion"] == "unit":
        require(result["chosen"] == (1, 1), "unit claim unresolved")
    return result


def trials(n=512, *, verbose=False):
    from triangle import solve
    from triangle_check import verify

    require(type(n) is int and n > 0, "positive trial count required")
    stats = Counter()
    claims = Counter()
    digest = sha256()
    for i, (p, bits) in enumerate(inputs(n)):
        digest.update(input_record(p, bits))
        # Work in squared norms at extra precision. Containment is still
        # checked for every log interval, regardless of this guard size.
        ref = Oracle(p, bits + 80)
        stats["inputs"] += 1
        stats["tables"] += len(ref.products)
        stats["labeled_tables"] += ref.labeled_tables
        stats["quadratic_inputs"] += "quadratics" in p
        stats["radius_inputs"] += "radius" in p
        stats["two_site_inputs"] += len(ref.sites) == 2
        stats["max_degree"] = max(stats["max_degree"], p["q"] * p["k"])
        for step_limit in (0, None) if i < 8 else (None,):
            state = solve(p, bits, steps=0) if step_limit == 0 else None
            doc = solve(p, bits, previous=state)
            report = verify(p, doc, bits=bits, exact=True)
            require(report["row_norms"] <= 6, "too many norm tests")
            stats["maximum_row_norms"] = max(stats["maximum_row_norms"], report["row_norms"])
            try:
                result = check_report(ref, bits, doc, report)
            except ValueError as exc:
                raise ValueError(
                    f"trial {i}, step_limit={step_limit}: {p}, {doc}, {report}"
                ) from exc
            stats["reports"] += 1
            stats["restart_requests"] += step_limit == 0
            stats["row_log_checks"] += len(report["rows"])
            stats["reports_with_canceled_ties"] += result["canceled_ties"] > 0
            stats["canceled_ties"] += result["canceled_ties"]
            claims[report["criterion"]] += 1
            if verbose:
                print(
                    f"trial {i} step_limit={step_limit} {report['criterion']} "
                    f"tables={result['tables']} labeled={result['labeled_tables']} "
                    f"ties={result['canceled_ties']}"
                )
    return dict(**stats, claims=dict(claims), input_sha256=digest.hexdigest())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=512)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    print(dumps(trials(args.n, verbose=args.verbose), indent=2, sort_keys=True))
