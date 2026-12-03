"""Check the eight follow-up files and write pooled smeared-mode ratios as CSV."""
import csv
import gzip
from math import cosh, isfinite, pi, sqrt
from pathlib import Path
from statistics import mean, stdev
import sys


def read_chain(folder, side, replica):
    seed = 31400000 + 100 * side + replica
    start = ("hot", "cold")[replica % 2]
    rows = []
    trace = []
    with gzip.open(folder / f"L{side}-ape3-{replica}.csv.gz", "rt") as source:
        for idx, row in enumerate(csv.DictReader(source), 1):
            settings = (int(row["L"]), float(row["beta"]), row["schedule"], row["start"],
                        int(row["seed"]), int(row["sweep"]), int(row["ape_steps"]))
            expected = (side, 2.4, "eto", start, seed, 1000 + 2 * idx, 3)
            if settings != expected:
                raise ValueError(f"Unexpected settings or missing rows: {settings} vs {expected}")
            x, y, p = map(float, (row["mode_ape"], row["mode_ape_twin"], row["plaquette_trace"]))
            if not all(map(isfinite, (x, y, p))):
                raise ValueError("Nonfinite data")
            rows.append((x*y, (x*x + y*y)/2))
            trace.append(p)
    if len(rows) != 4096:
        raise ValueError(f"Expected 4096 paired rows; found {len(rows)}")
    return rows, mean(trace)


def moments(rows):
    return mean(row[0] for row in rows), mean(row[1] for row in rows)


def pooled_error(chains, block_size):
    blocks = [moments(chain[i:i+block_size]) for chain in chains
              for i in range(0, len(chain), block_size)]
    if any(len(chain) % block_size for chain in chains):
        raise ValueError("Unbalanced blocks")
    n, d = moments(blocks)
    ratio = n/d
    influence = [(nb - ratio * db)/d for nb, db in blocks]
    return ratio, stdev(influence) / sqrt(len(influence))


def main(folder):
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(["L", "beta", "schedule", "ape_steps", "pairs", "criterion_ceiling",
                     "R_ape", "R_minus_ceiling", "SE64pairs", "SE256pairs", "SE512pairs",
                     "SE_chains", "R_hot0", "R_cold1", "R_hot2", "R_cold3",
                     "trace_hot", "trace_cold"])
    for side in (4, 6):
        data = [read_chain(folder, side, r) for r in range(4)]
        chains = [chain for chain, _ in data]
        traces = [tr for _, tr in data]
        ratio, se_chain = pooled_error(chains, 4096)
        se = [pooled_error(chains, b)[1] for b in (64, 256, 512)]
        individual = [n/d for n,d in map(moments, chains)]
        ceiling = cosh(0.75 * 2 * pi / side)**-2
        values = [ceiling, ratio, ratio-ceiling, *se, se_chain, *individual,
                  mean(traces[::2]), mean(traces[1::2])]
        output.writerow([side, 2.4, "eto", 3, sum(map(len, chains)),
                         *(f"{x:.9g}" for x in values)])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
