"""Compile selected certificates to integer projector instructions."""
from pathlib import Path
import argparse
import check
from poly import read, save, require
import walk
import walk_check


def selected():
    picks = {}
    for name in ("edge-2-4", "edge-4-8", "wave-2-4", "wave-8-1", "complex-3-3",
                 "thermal-2-4", "entropy-3-8"):
        picks[name] = ["effects", "exact", "carrier"]
    return picks


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent/"results")
    ap.add_argument("--case", action="append")
    args = ap.parse_args()
    for name, methods in selected().items():
        if args.case and name not in args.case:
            continue
        folder = args.root/name
        data = read(folder/"input.json")
        for mode in methods:
            cert = read(folder/(mode+".json"))
            dst = folder/(mode+".walk.json")
            if not dst.exists():
                plan = walk.program(data, cert)
                report = walk_check.verify(data, cert, plan)
                require(report["circuit_bias"] <= check.Q(1, 1000),
                        "review gate precision for "+str(dst))
                save(dst, plan)
            report = walk_check.verify(data, cert, read(dst))
            require(report["circuit_bias"] <= check.Q(1, 1000), "large implementation error")
            print(name, mode, report["depth"], float(report["circuit_bias"]), flush=True)


if __name__ == "__main__":
    main()
