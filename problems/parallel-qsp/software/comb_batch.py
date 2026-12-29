#!/usr/bin/env python3
"""Build or verify the comb tables. Existing per-case certificates are checked on restart."""

from argparse import ArgumentParser
from csv import DictWriter
from fractions import Fraction as Q
from io import StringIO
from math import isqrt
from pathlib import Path

from comb_check import check, trials
from solve import save
from verify import read, require

CASES = (
    (4, 32),
    (8, 32),
    (4, 64),
    (8, 64),
    (16, 64),
    (16, 96),
    (24, 96),
    (4, 128),
    (16, 128),
    (32, 128),
    (36, 144),
    (4, 256),
    (16, 256),
    (32, 256),
    (64, 256),
    (32, 512),
    (64, 512),
    (128, 512),
    (4, 1024),
    (64, 1024),
    (256, 1024),
)


def decimal(q, upper=True, places=10):
    n = 10**places
    v = Q(q) * n
    k = -(-v // 1) if upper else v // 1
    return f"{k // n}.{k % n:0{places}d}"


def scaled(a, p):
    # Independent-trial bound for tolerance 1/(40 sqrt p)
    return -(-(11805 * p * a * a) // 1)


def rows(v):
    m, p = v["m"], v["p"]
    a, g = v["S"]
    h, H = v["split"]
    b = v["cap"]
    mix = v["mix"]
    core = {"m": m, "p": p, "degree": 4 * b, "depth": b}
    r = {
        **core,
        "boxes": v["intervals"],
        "S_lo": decimal(a, False),
        "S_hi": decimal(g),
        "split_amplitude_lo": decimal(h, False),
        "split_amplitude_hi": decimal(H),
        "direct": trials(Q(1)),
        "split_lo": trials(h),
        "split_hi": trials(H),
        "signed": trials(v["signed"]),
        "appendix": trials(v["appendix"]),
        "mixed_lo": trials(v["mix_lower"]),
        "mixed_hi": trials(mix),
        "approx_uniform_hi": decimal(Q(3, 10 * p)),
        "approx_trace_hi": decimal(Q(10**14, 2 * p * isqrt(p * 10**28))),
    }
    t = {
        **core,
        "signed_A_hi": decimal(v["signed"]),
        "appendix_A_hi": decimal(v["appendix"]),
        "mixed_A_lo": decimal(v["mix_lower"], False),
        "mixed_A_hi": decimal(mix),
        "serial_scale_hi": decimal(v["qscale"]),
        "tail_hi": decimal(v["tail"], places=50),
        "scaled_direct": scaled(Q(1), p),
        "scaled_split_lo": scaled(h, p),
        "scaled_split_hi": scaled(H, p),
        "scaled_signed": scaled(v["signed"], p),
        "scaled_appendix": scaled(v["appendix"], p),
        "scaled_mixed_lo": scaled(v["mix_lower"], p),
        "scaled_mixed_hi": scaled(mix, p),
        "direct_queries": 2 * b,
        "signed_mean_queries_hi": decimal(v["mean_queries_signed"]),
        "mixed_mean_queries_hi": decimal(v["mean_queries_mix"]),
        "appendix_mean_queries_hi": decimal(v["mean_queries_appendix"]),
        "mixed_mean_copies_hi": decimal(v["mean_copies_mix"]),
        "W_direct": 1 + b,
    }
    for name in ("W_signed", "W_appendix", "W_mix"):
        t["schedule_" + name + "_lo"] = decimal(v[name][0], False, 6)
        t["schedule_" + name + "_hi"] = decimal(v[name][1], True, 6)
    return r, t


def table(rows, path, build):
    buf = StringIO()
    w = DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
    blob = buf.getvalue().encode()
    if build and not path.exists():
        path.write_bytes(blob)
    require(path.read_bytes() == blob, "table mismatch " + path.name)


def replay(folder, build=False):
    if build:
        folder.mkdir(parents=True, exist_ok=True)
    samples = []
    for m, p in CASES:
        path = folder / f"comb-{m}-{p}.json"
        if build and not path.exists():
            from comb import solve

            save(solve(m, p), path)
        report = check(read(path), (m, p))
        samples.append(rows(report))
        x = samples[-1][0]
        print(m, p, "mixed", x["mixed_lo"], x["mixed_hi"], "certified", flush=True)
    for name, group in zip(
        ("certified", "resources"), zip(*samples, strict=True), strict=True
    ):
        table(group, folder / (name + ".csv"), build)


if __name__ == "__main__":
    a = ArgumentParser(description=__doc__)
    a.add_argument("folder", type=Path)
    a.add_argument("--build", action="store_true")
    args = a.parse_args()
    replay(args.folder, args.build)
