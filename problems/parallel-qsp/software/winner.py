#!/usr/bin/env python3
"""Refine checked search transcripts until a winner is proved or a budget is reached.

A complete transcript is sufficient if its relative gap is below the
algebraic separation threshold, even if there are accidental exact ties.
Most cases close much earlier by strict comparisons and common maxima.
"""
from argparse import ArgumentParser
from pathlib import Path

from solve import advance, create, resume
from verify import check, read, require, separation_gap


def refine(poly, k, output, start=16, ceiling=256, nodes=100000, continuing=False, sample=256):
    """The node budget applies per invocation, across precision stages."""
    require(k >= 1 and start >= 1 and ceiling >= start and nodes >= -1,
            "invalid width, gap or node budget")
    output = Path(output)
    gap = start
    rec = None
    if continuing:
        rec, data, report = resume(output, poly, k)
        gap = rec["job"]["gap"]
    else:
        require(not output.exists(), "choose a fresh output or use --resume")
    while True:
        if rec is None:
            accuracy = max(36, gap+k.bit_length()+8)
            rec, data = create(poly, k, bits=max(128, 2*accuracy+32), accuracy=accuracy,
                               gap=gap, sample=sample)
            report = None
        if report is None or report["status"] == "partial":
            before = rec["job"]["nodes"]
            advance(rec, data, output, None if nodes == -1 else nodes)
            report = check(read(output), poly, k)
            if nodes >= 0:
                nodes -= rec["job"]["nodes"]-before
        if report["winner_proved"] or report["status"] == "partial":
            return gap, report
        threshold = separation_gap(rec["roots"], data.n, k)
        require(gap < threshold, "separation threshold failed to close the gap")
        if gap >= ceiling or nodes == 0:
            return gap, report
        gap = min(2*gap, ceiling, threshold)
        rec = None


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("-k", "--threads", type=int, default=2)
    p.add_argument("--start", type=int, default=16, help="initial relative gap bits")
    p.add_argument("--max-gap", type=int, default=256, help="last precision stage in bits")
    p.add_argument("--nodes", type=int, default=100000, help="additional DFS nodes or -1")
    p.add_argument("--resume", action="store_true")
    a = p.parse_args()
    if a.input.resolve() == a.output.resolve():
        p.error("specify different files")
    gap, result = refine(read(a.input), a.threads, a.output, a.start, a.max_gap, a.nodes, a.resume)
    if not result["winner_proved"]:
        p.exit(2, f"Verified {result['status']} at {gap} gap bits. "
               "Winner unresolved within budget. Use --resume with more nodes or more gap bits.\n")
    method = "algebraic separation" if result["by_separation"] else "direct check"
    print(f"Exact winner by {method}, {gap} gap bits.")
    print("Squared optimum (rounded)", *map(float, result["optimal_squared"]))


if __name__ == "__main__":
    main()
