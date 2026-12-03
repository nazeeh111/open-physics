"""Analyze the preregistered same-order twin parity measurements."""
import csv
import gzip
from math import cosh, fsum, isfinite, pi, sqrt
from pathlib import Path
from statistics import mean, stdev
import sys


def read_chain(folder, side, replica):
    moments, traces, errors = [], [], []
    path = folder / f"L{side}-parity-{replica}.csv.gz"
    with gzip.open(path, "rt") as file:
        for index, r in enumerate(csv.DictReader(file), 1):
            settings = (int(r["L"]), float(r["beta"]), r["schedule"], r["start"],
                        int(r["seed"]), int(r["sweep"]), int(r["ape_steps"]))
            expected = (side, 2.4, "eto", ("hot", "cold")[replica % 2],
                        47900000 + 100*side + replica, 1000 + 2*index, 3)
            if settings != expected:
                raise ValueError(f"{path}: expected {expected}, got {settings}")
            e0, o0, e1, o1, e2, o2 = [float(r[k]) for k in
                ("even_before", "odd_before", "even_after", "odd_after", "even_twin", "odd_twin")]
            full = [float(r[k]) for k in ("ape_before", "mode_ape", "mode_ape_twin")]
            trace = float(r["plaquette_trace"])
            if not all(isfinite(v) for v in [e0, o0, e1, o1, e2, o2, trace, *full]):
                raise ValueError(f"{path}: nonfinite row {index}")
            errors.append(max(abs(f-e-o) for f,e,o in zip(full, (e0,e1,e2), (o0,o1,o2))))
            moments.append((e1*e2, (e1*e1+e2*e2)/2, o1*o2, (o1*o1+o2*o2)/2,
                            e0*o0, e0*e0, o0*o0, o0*(e1+e2)/2))
            traces.append(trace)
    if len(moments) != 4096 or max(errors) > 1e-12:
        raise ValueError(f"{path}: incorrect row count or parity decomposition")
    return moments, mean(traces), max(errors)


def sums(data):
    return tuple(fsum(col) for col in zip(*data))


def estimates(m):
    ne, de, no, do, co, ve, vo, cross = m
    scale = sqrt(ve*vo)
    re, ro = ne/de, no/do
    snapshot = co/scale
    corr2 = snapshot*snapshot
    after = cross/scale
    return re, ro, corr2, re-corr2, snapshot, after, after-snapshot


def jackknife(chains, length):
    blocks = [sums(chain[i:i+length]) for chain in chains for i in range(0,len(chain),length)]
    total = sums(blocks)
    deleted = [estimates([x-y for x,y in zip(total,b)]) for b in blocks]
    count = len(blocks)
    return [stdev(col)*(count-1)/sqrt(count) for col in zip(*deleted)]


def main(folder):
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["L","beta","schedule","ape_steps","pairs","statistic","estimate",
                  "criterion_ceiling","minus_ceiling","SE64pairs","SE256pairs","SE512pairs",
                  "SE_chains","hot0","cold1","hot2","cold3","trace_hot","trace_cold",
                  "max_parity_sum_error"])
    names = ["R_even","R_odd","Corr_pre_squared","R_even_minus_Corr_pre_squared",
             "snapshot_before","snapshot_after","snapshot_difference"]
    for side in (4,6):
        data = [read_chain(folder,side,i) for i in range(4)]
        chains = [x[0] for x in data]
        traces = [x[1] for x in data]
        error = max(x[2] for x in data)
        per_chain = [sums(chain) for chain in chains]
        result = estimates(sums(per_chain))
        individual = [estimates(x) for x in per_chain]
        se = [jackknife(chains, n) for n in (64,256,512,4096)]
        ceiling = cosh(.75*2*pi/side)**-2
        for i, name in enumerate(names):
            target = [ceiling, result[i]-ceiling] if i<3 else ["",""]
            values = [result[i], *target, *(b[i] for b in se), *(x[i] for x in individual),
                      mean(traces[::2]),mean(traces[1::2]),error]
            out.writerow([side,2.4,"eto",3,sum(map(len,chains)),name,
                          *(f"{v:.9g}" if isinstance(v,float) else v for v in values)])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
