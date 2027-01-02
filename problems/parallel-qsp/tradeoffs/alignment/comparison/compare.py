"""Compare the sorting allocation with 14 proven optimal two-way splits.

The reference reader and paired inputs are byte copies from open-physics
e953a79f710e4bfa72b161f3959cc9db4d69f3c4. No network access is needed.
"""
from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from math import ceil, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "source"
ORDERED = HERE.parent / "algorithm"
SIZES = (7, 15, 31, 63, 127, 255, 511)
TAGS = tuple(f"{family}-{m}" for m in SIZES for family in ("peak", "move"))
BITS = 32


def require(test, message):
    if not test:
        raise ValueError(message)


def check_sources():
    names = {"probe_check.py"}
    for tag in TAGS:
        names.update((tag + ".json", tag + ".proof.json"))
    expected = {"source/" + x for x in names}
    lines = (HERE / "source.txt").read_text(encoding="ascii").splitlines()
    for line in lines:
        fingerprint, name = line.split("  ")
        require(name in expected, f"missing or repeated source entry {name}")
        expected.remove(name)
        require(sha256((HERE / name).read_bytes()).hexdigest() == fingerprint,
                f"source changed at {name}")
    require(not expected, "incomplete reference list")


check_sources()
sys.path[:0] = [str(ORDERED), str(REFERENCE)]
import probe_check
from certify import certify, verify
from endpoint import allocate
from packet_io import encode, problem, read
from paired import reassign


def fixed(i, places):
    scale = 10**places
    return f"{i//scale}.{i%scale:0{places}d}"


def sqrt_interval(x, places):
    """Decimal outward enclosure of the square root of a positive rational."""
    scale = 10**places
    a = isqrt((x.numerator * scale**2) // x.denominator)
    exact = a*a*x.denominator == x.numerator * scale**2
    return fixed(a, places), fixed(a + int(not exact), places)


def exp_bound(x, up):
    """Rational bounds from the exponential series and a geometric tail."""
    require(0 <= x <= 1, "paired price outside diagnostic range")
    term = total = Q(1)
    for j in range(1, 33):
        term *= x/j
        total += term
    return total + (2*term*x/33 if up else 0)


def checked(data, rows, tag, folder, match):
    """Check the exact layout separately from the continuous norm certificate."""
    proof = read(HERE / folder / (tag + ".json"))
    require(proof["bits"] == BITS and proof["cut"] == -2 and proof["rows"] == rows,
            f"{tag}: unexpected allocation or scale")
    if match:
        regenerated = certify(data, rows, BITS, cut=-2)
        require(encode(regenerated) == encode(proof), f"{tag}: witness drift")
    _, result, cells = verify(data, proof)
    return result, cells


def benchmark(tag, match):
    instance = REFERENCE / (tag + ".json")
    reference = REFERENCE / (tag + ".proof.json")
    original = probe_check.read(instance)
    # Both assignments see only the inventory. Neither uses the two interior
    # probes, the reference split, the scores or an optimal cost.
    data = {"k": original["k"], "quadratics": original["types"]}
    k, n, sites = problem(data)
    require(k == 2 and n % 2 == 0, "expected two equal slots")
    rows, meta = allocate(data)
    require(meta["cut"] == -2, "unexpected solver mode")
    alternative = reassign(data, rows)

    ref = probe_check.verify(original, probe_check.read(reference))
    require(probe_check.inventory(original) == sites and ref["amplitude_degree"] == n,
            "different inventories")
    require(ref["intervals"] == 12 and ref["degree_in_cover"] == 10,
            "unexpected public certificate shape")
    optimum2 = ref["squared"]
    first, cells = checked(data, rows, tag, "receipts", match)
    second, pair_cells = checked(data, alternative, tag, "paired", match)
    require(second["log_cost"][1] < first["log_cost"][0], "improvement unproved")

    lo, hi = first["amplitude_millionths"]
    lo2, hi2 = Q(lo**2, 10**12), Q(hi**2, 10**12)
    # For the almost-optimal proposal use the more precise log data. The
    # exponent is doubled because the public reader certifies K squared.
    l, h = second["log_cost"]
    scale = 1 << (BITS + 6)
    left = exp_bound(Q(2*l, scale), False)
    right = exp_bound(Q(2*h, scale), True)
    require(1 <= optimum2 < left <= right < lo2 <= hi2, "strict gaps not certified")
    require(right < optimum2 * Q(10000002, 10000000)**2, "paired tolerance exceeded")
    require(optimum2 * Q("3.0314")**2 < lo2 and hi2 < optimum2 * Q("36.7584")**2,
            "default ratio outside reported bounds")
    require(ceil(73780*optimum2**2) == ceil(73780*right**2) == 128459,
            "direct trial prescription changed")

    opt_lo, opt_hi = sqrt_interval(optimum2, 10)
    ordered = dict(tag=tag, amplitude_degree=n, response_degree=2*n, degree_per_factor=n//2,
                   optimal_K_lo=opt_lo, optimal_K_hi=opt_hi,
                   sorted_K_lo=fixed(lo, 6), sorted_K_hi=fixed(hi, 6),
                   ratio_lo=sqrt_interval(lo2 / optimum2, 6)[0],
                   ratio_hi=sqrt_interval(hi2 / optimum2, 6)[1], sorted_cells=cells,
                   optimal_trials=ceil(73780 * optimum2**2),
                   sorted_trials_lo=ceil(73780 * lo2**2),
                   sorted_trials_hi=ceil(73780 * hi2**2))
    paired = dict(tag=tag, paired_K_lo=sqrt_interval(left, 10)[0],
                  paired_K_hi=sqrt_interval(right, 10)[1],
                  ratio_lo=sqrt_interval(left / optimum2, 10)[0],
                  ratio_hi=sqrt_interval(right / optimum2, 10)[1],
                  paired_cells=pair_cells, paired_trials_lo=ceil(73780 * left**2),
                  paired_trials_hi=ceil(73780 * right**2))
    return ordered, paired


def check_table(name, items, tag):
    text = StringIO(newline="")
    writer = DictWriter(text, fieldnames=list(items[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(items)
    stored = (HERE / name).read_text(encoding="ascii")
    if tag:
        header, *lines = stored.splitlines()
        stored = "\n".join([header] + [x for x in lines if x.split(",")[0] == tag]) + "\n"
    require(stored == text.getvalue(), f"{name} changed")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=TAGS, help="check one inventory")
    parser.add_argument("--match", action="store_true", help="also regenerate all norm witnesses")
    args = parser.parse_args()
    baseline, variation = [], []
    for tag in ((args.case,) if args.case else TAGS):
        first, second = benchmark(tag, args.match)
        baseline.append(first)
        variation.append(second)
        print(f"{tag:8}  default / optimum [{first['ratio_lo']}, {first['ratio_hi']}]  "
              f"paired / optimum [{second['ratio_lo']}, {second['ratio_hi']}]", flush=True)
    check_table("results.csv", baseline, args.case)
    check_table("paired.csv", variation, args.case)
    print("Verified", len(baseline), "global optima and", 2*len(baseline), "allocations.")


if __name__ == "__main__":
    main()
