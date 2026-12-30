"""Rebuild archived tests, their segment proof and the application to states.

Run with the pinned Lean project under lake env. The two endpoints are
zero-based and the second is excluded. Use --generate-only to inspect
the declarations before compilation, then --resume in the same directory.
The whole archive is a long computation. Generating its sources proves nothing.
"""
from pathlib import Path
import argparse
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import additional_checks
import closed_band
import cover_segments as seg
import interval_replay as iv
import matrix_table
import proof_queue
import seven_replay
from record_replay import require


def validate_plan(rows, items, lo, hi):
    """Independent accounting. Lean checks the actual decisions and joins."""
    iv.bounds(lo, hi)
    require(len(rows) == iv.WIDTH, "wrong archive length")
    names = [n for n, _ in items]
    require(len(set(names)) == len(names), "repeated module")
    fresh = set(range(lo, hi)).difference(seg.OLD)
    expected = {(i, side) for i in fresh for side in ("Matrix", "Disk")}
    tests, leaves, blocks = set(), [], []
    for n, text in items:
        match = re.fullmatch(r"Proof(Matrix|Disk)(\d{4})", n)
        if match:
            side, i = match[1], int(match[2])
            require((i, side) in expected, "unexpected decision "+n)
            require(text == iv.decision(i, rows[i][0], side), "modified decision "+n)
            tests.add((i, side))
        elif n.startswith("Segment"):
            match = re.fullmatch(r"Segment(\d{4})To(\d{4})", n)
            require(match is not None, "invalid block name")
            a, b = int(match[1]), int(match[2])
            require(a < b <= a+16 and b <= hi, "block endpoints")
            blocks.append((a, b))
            found = re.findall(r"^theorem leaf(\d+) : Segment (\d+) (\d+) :=\n  (.*)$", text, re.M)
            require(len(found) == b-a, "wrong leaf count "+n)
            for i, (k, start, stop, reason) in enumerate(found, a):
                require((int(k), int(start), int(stop)) == (i, i, i+1), "leaf address")
                if i in fresh:
                    target = f"Segment.pair ({i} : Address) Checked.matrix{i} Checked.disk{i}"
                else:
                    target = f"Segment.one ({i} : Address) {seg.OLD[i]}"
                require(reason == target, "mismatched pair at "+str(i))
                leaves.append(i)
        else:
            require(n in ("ArchiveSegment", "CompleteApplication"), "unexpected stage "+n)
    require(tests == expected, "missing decision")
    require(leaves == list(range(lo, hi)), "coverage gap or repeated leaf")
    require(blocks and blocks[0][0] == lo and blocks[-1][1] == hi and
            all(u[1] == v[0] for u, v in zip(blocks, blocks[1:])), "noncontiguous blocks")
    by_name = dict(items)
    require(by_name.get("ArchiveSegment") == seg.terminal(lo, hi), "wrong interval conclusion")
    if (lo, hi) == (0, iv.WIDTH):
        require(names[-2:] == ["ArchiveSegment", "CompleteApplication"] and
                by_name["CompleteApplication"] == seg.complete_application(), "no global proof target")
    else:
        require(names[-1] == "ArchiveSegment" and "CompleteApplication" not in names,
                "partial segment emitted the unrestricted application")
    return len(fresh), len(blocks)


def options(lo, hi, band, additional):
    iv.bounds(lo, hi)
    require(not band or hi-lo <= 80, "the band application takes at most 80 addresses")
    if additional is not None:
        require(band, "additional individual checks use --band")
        additional_checks.selection(lo, hi, additional)


def prepare(dest, lo, hi, catalogue=None, band=False, additional=None):
    options(lo, hi, band, additional)
    dest.mkdir(parents=True, exist_ok=False)
    order, expected = seven_replay.prepare(dest, True, catalogue)
    src = dest/"CQC"
    rows = matrix_table.load(dest/"plans", src)
    items = list(seg.generate(rows, lo, hi))
    count, blocks = validate_plan(rows, items, lo, hi)
    if band:
        items.extend(closed_band.generate(rows, lo, hi))
    if additional is not None:
        items.extend(additional_checks.generate(rows, lo, hi, additional))
    for n, text in items:
        with (src/(n+".lean")).open("x") as f:
            f.write(text)
        order.append(n)
    proof_queue.keep(dest/"prefix.txt", expected)
    plan = dict(lo=lo, hi=hi, band=band, additional=additional,
                order=order, graph=proof_queue.sources(src, order),
                prefix=proof_queue.digest(dest/"prefix.txt"), new=count, blocks=blocks)
    proof_queue.keep(dest/"plan.json", proof_queue.encode(plan))
    print(f"Prepared {count} new interval pairs, {blocks} blocks, {len(order)} modules. "
          "This step did not run Lean.", flush=True)
    return order, expected


def resume(dest, lo, hi, band=False, additional=None):
    """Resume a trusted local plan. Changed sources require a new directory."""
    options(lo, hi, band, additional)
    plan = json.loads((dest/"plan.json").read_bytes())
    require(plan.get("additional") == additional, "different additional checks")
    require((lo, hi, band) == (plan["lo"], plan["hi"], plan.get("band", False)),
            "different interval or application")
    src = dest/"CQC"
    order = plan["order"]
    require(proof_queue.sources(src, order) == plan["graph"], "modified sources")
    require(proof_queue.digest(dest/"prefix.txt") == plan["prefix"], "changed prefix")
    rows = matrix_table.load(dest/"plans", src)
    extra = list(seg.generate(rows, lo, hi))
    validate_plan(rows, extra, lo, hi)
    if band:
        extra.extend(closed_band.generate(rows, lo, hi))
    if additional is not None:
        extra.extend(additional_checks.generate(rows, lo, hi, additional))
    require(order[-len(extra):] == [n for n, _ in extra], "plan changed")
    for n, text in extra:
        require((src/(n+".lean")).read_text() == text, "generated proof differs: "+n)
    return order, (dest/"prefix.txt").read_bytes()


def finish(dest, order, expected, lo, hi, jobs):
    reports = proof_queue.build(dest, order, expected, jobs)
    whole = lo == 0 and hi == iv.WIDTH
    name = "CQC.Cover.Support.complete_bits" if whole else seg.NS+".Assembly.remaining"
    if order[-1] in ("ClosedBand", "Progress"):
        name = ("CQC.Cover.Support.from_unfinished_tests" if order[-1] == "Progress" else
                "CQC.Cover.Support.from_residual")
        require(b"'CQC.Cover.Support.closed_band' " in reports, "missing unconditional band")
    require(reports.decode().splitlines()[-1].startswith("'"+name+"' "), "wrong last declaration")
    if whole:
        print("Lean checked all 1,753 pairs and the application to arbitrary states in bits.")
    elif order[-1] in ("ClosedBand", "Progress"):
        print(f"Lean checked [{lo}, {hi}) and the all-rank band in bits. "
              "The unrestricted implication has a residual hypothesis.")
    else:
        print(f"Lean checked [{lo}, {hi}). The global result retains the outside addresses.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("lo", type=int, help="first address")
    p.add_argument("hi", type=int, help="first excluded address")
    p.add_argument("--catalogue", type=Path, help="reuse 209 digest-checked sources")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--band", action="store_true",
                   help="prove the bit inequality on a single closed box tiled by this range")
    p.add_argument("--additional", type=Path,
                   help="JSON lists of additional Matrix and Disk addresses outside the band")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--generate-only", action="store_true")
    mode.add_argument("--resume", action="store_true", help="use this trusted local build")
    a = p.parse_args()
    require(a.jobs >= 1, "positive worker count")
    require(not (a.resume and a.catalogue), "use the existing catalogue when resuming")
    dest = a.directory.resolve()
    more = json.loads(a.additional.read_bytes()) if a.additional else None
    if a.additional:
        require(type(more) is dict, "expected a JSON object")
    if a.resume:
        order, expected = resume(dest, a.lo, a.hi, a.band, more)
    else:
        cat = a.catalogue.resolve() if a.catalogue else None
        order, expected = prepare(dest, a.lo, a.hi, cat, a.band, more)
    if not a.generate_only:
        finish(dest, order, expected, a.lo, a.hi, a.jobs)


if __name__ == "__main__":
    main()
