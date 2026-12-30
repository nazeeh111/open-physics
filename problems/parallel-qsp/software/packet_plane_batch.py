"""Generate or independently replay compact proofs. No optimization on replay."""

from argparse import ArgumentParser
from csv import DictWriter
from io import StringIO
from pathlib import Path

from packet_examples import examples
from packet_planes_check import verify
from packet_reference import LN2, LN2_HI
from solve import save
from verify import read, require


def overlap(out, report):
    a, b = report["log_K"]["minimum"]
    scale = 1 << report["log_K"]["denominator_power"]
    l, r = out["squared_log"]
    dyad = 2 << out["bits"]
    require(
        l * LN2 * scale <= b * dyad and a * dyad <= r * LN2_HI * scale,
        "disjoint optima",
    )


def main(base, build=False):
    folder = base / "lines"
    if build:
        folder.mkdir(exist_ok=True, parents=True)
    out = StringIO()
    writer = None
    for name, spec in examples():
        file = folder / (name + ".json")
        n = sum(t[2] for t in spec["types"])
        bits = max(88, n.bit_length() + 64)
        if name == "cloud-7":
            bits = 180
        if build and not file.exists():
            from packet_planes import proposed

            try:
                doc = proposed(spec, bits)
                verify(spec, doc, True)
                save(doc, file)
            except (ValueError, ArithmeticError) as e:
                print(name, "failed", e, flush=True)
                continue
        proof = read(file)
        require(proof["bits"] == bits, "precision")
        ans = verify(spec, proof, True)
        references = []
        if not name.startswith("cloud") and ans["types"] <= 3:
            from triangle_check import verify as triangle

            item = {"k": 2, "q": n // 2, "quadratics": spec["types"]}
            old = triangle(
                item, read(base / "reference" / (name + ".json")), bits=64, exact=True
            )
            overlap(ans, old)
            references.append("triangle")
        row = {
            "case": name,
            "n": n,
            "types": ans["types"],
            "pairs": ans["probes"],
            "u": ans["direction"][0],
            "v": ans["direction"][1],
            "K_lo": ans["K"][0],
            "K_hi": ans["K"][1],
            "trials_lo": ans["trials"][0],
            "trials_hi": ans["trials"][1],
            "bytes": file.stat().st_size,
            "other": " ".join(references),
        }
        if not writer:
            writer = DictWriter(out, list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        print(name, n, ans["types"], ans["probes"], *ans["K"], flush=True)
    tab = folder / "certified.csv"
    require(out.getvalue().count("\n") == 62, "missing case")
    if build and not tab.exists():
        tab.write_bytes(out.getvalue().encode())
    require(tab.read_bytes() == out.getvalue().encode(), "changed line table")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    main(args.base, args.build)
