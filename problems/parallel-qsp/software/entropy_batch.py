#!/usr/bin/env python3
"""Verify or regenerate the structured entropy benchmarks, one case at a time."""
from argparse import ArgumentParser
import csv
import io
from pathlib import Path

from entropy_check import verify, display
from verify import read, require

ROOT = Path(__file__).resolve().parents[1]
PARAMS = [(k, c, r, m, width, 80)
          for r, m, width, offsets in [(8, 1024, 144, (5, 5)),
                                      (16, 4096, 304, (6, 5)),
                                      (32, 10240, 480, (6, 6))]
          for k, c in enumerate(offsets, 2)]


def name(a):
    return f"entropy-{a[0]}-{a[2]}"


def check_case(folder, params, write):
    path = folder/(name(params)+".json")
    missing = not path.exists()
    if missing and write:
        from entropy_design import design
        doc = design(*params)
    else:
        doc = read(path)
    r = verify(doc, params, "1/100")
    require(r["signed_amplitude"] > r["amplitude"] and
            r["direct_weighted"] > r["unary_weighted_upper"] and
            r["direct_runs"] > r["serial_cheb_runs"], "cost ordering changed")
    if missing and write:
        from solve import save
        save(doc, path)
        require(read(path) == doc, "readback mismatch")
    return {key: display(value) for key, value in r.items()}


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("directory", nargs="?", type=Path, default=ROOT/"entropy")
    p.add_argument("--write", action="store_true",
                   help="create missing proofs and rebuild the CSV after verification")
    p.add_argument("--only", choices=list(map(name, PARAMS)))
    args = p.parse_args()
    if args.write:
        require(args.directory.resolve() != (ROOT/"results").resolve(), "separate the suites")
        args.directory.mkdir(parents=True, exist_ok=True)
    rows = []
    for params in PARAMS:
        if args.only and name(params) != args.only:
            continue
        row = check_case(args.directory, params, args.write)
        rows.append(row)
        print(name(params), "degree", row["degree"], "bias at most", row["trace_bias"],
              "direct runs", row["direct_runs"], flush=True)
    if args.only:
        return
    out = io.StringIO()
    w = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    file = args.directory/"costs.csv"
    if args.write:
        file.write_text(out.getvalue())
    require(file.read_text() == out.getvalue(), "stale entropy table")


if __name__ == "__main__":
    main()
