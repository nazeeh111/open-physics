"""Reproduce the checked band and the exact remaining finite obligations.

A clean run includes the seven previously checked rows and their physical
prerequisites. It then checks the published decisions and one combined Lean
module. For source comparison alone use --compare in a new directory.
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
import cover_segments
import matrix_table
import proof_queue
import run_table
import segment_replay
import seven_replay
from record_replay import require


def application(items):
    """Compile the short joining theorems together, keeping the arithmetic modular."""
    calculations = [(n, t) for n, t in items if n.startswith("Proof")]
    imports = ["ClosedSubcover"]+[n for n, _ in calculations]
    head = "".join("import CQC."+n+"\n" for n in imports)
    parts = []
    for name, text in items:
        if name in imports:
            continue
        require(name.startswith("Segment") or name in ("ArchiveSegment", "ClosedBand", "Progress"),
                "unexpected declaration group "+name)
        body = re.sub(r"^import CQC\.\w+\n", "", text, flags=re.M).strip()
        require(body.count("noncomputable section") == 1, "unbalanced scope in "+name)
        parts.append(body+"\nend\n")
    return calculations+[("VerifiedStrip", head+"\n"+"\n".join(parts))]


def generate(rows, request):
    require(set(request) == {"lo", "hi", "more"}, "band request")
    lo, hi, more = (request[k] for k in ("lo", "hi", "more"))
    segment_replay.options(lo, hi, True, more)
    require(more is not None, "separate residual counts are required")
    steps = list(cover_segments.generate(rows, lo, hi))
    segment_replay.validate_plan(rows, steps, lo, hi)
    steps.extend(closed_band.generate(rows, lo, hi))
    steps.extend(additional_checks.generate(rows, lo, hi, more))
    combined = application(steps)
    common = ("ClosedSubcover", (HERE/"CQC/ClosedSubcover.lean").read_text())
    names = [name for name, _ in combined]
    require(len(names) == len(set(names)) and names[-1] == "VerifiedStrip", "order")
    return [common, *combined]


def restore(dest):
    src = dest/"CQC"
    request = json.loads((HERE/"band.json").read_bytes())
    rows = matrix_table.load(dest/"plans", src)
    files = generate(rows, request)
    for n, t in files:
        name = n+".lean"
        require(t.encode() == (HERE/"CQC"/name).read_bytes(), "source mismatch in "+n)
        proof_queue.keep(src/name, t.encode())
    expected = (HERE/"band-axioms.txt").read_bytes()
    start, reports = 0, expected.decode().splitlines(keepends=True)
    for n, text in files:
        count = len(re.findall(r"^#print axioms (\S+)$", text, re.M))
        require(count, "no declaration reports for "+n)
        proof_queue.validate_report(src/(n+".lean"), "".join(reports[start:start+count]))
        start += count
    require(len(reports) == start and
            reports[-1].startswith("'CQC.Cover.Support.from_unfinished_tests' "),
            "missing conditional result")
    print(f"Compared {len(files)} source files and {len(reports)} report names.", flush=True)
    return [n for n, _ in files], expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new output directory, or prior local run with --resume")
    p.add_argument("--catalogue", type=Path, help="reuse verified fixed sources")
    p.add_argument("--jobs", type=int, default=1, help="parallel Lean processes")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--compare", action="store_true", help="compare only, without running Lean")
    mode.add_argument("--resume", action="store_true", help="resume the same trusted local build")
    mode.add_argument("--generate-only", action="store_true", help="prepare all sources without Lean")
    args = p.parse_args()
    dest = args.directory.resolve()
    require(args.jobs >= 1 and not (args.catalogue and (args.compare or args.resume)), "options")
    if not args.resume:
        dest.mkdir(parents=True, exist_ok=False)
    if args.compare:
        run_table.generate(dest)
        restore(dest)
        print("Source comparison only. No new proof was checked.")
        return
    if args.resume:
        base = json.loads((dest/"band-prefix.json").read_bytes())
        order = base["order"]
        require(len(order) == 666 and order[-1] == "SevenRows", "base plan")
        expected = (dest/"prefix.txt").read_bytes()
        require(proof_queue.digest(dest/"prefix.txt") == base["prefix"], "report prefix")
    else:
        catalogue = args.catalogue.resolve() if args.catalogue else None
        order, expected = seven_replay.prepare(dest, True, catalogue)
        proof_queue.keep(dest/"prefix.txt", expected)
        base = dict(order=order, prefix=proof_queue.digest(dest/"prefix.txt"))
        proof_queue.keep(dest/"band-prefix.json", proof_queue.encode(base))
    extra, reports = restore(dest)
    order = order+extra
    plan = proof_queue.sources(dest/"CQC", order)
    proof_queue.keep(dest/"band-plan.json", proof_queue.encode(plan))
    print(f"Prepared {len(order)} modules. Compilation is separate.", flush=True)
    if args.generate_only:
        return
    checked = proof_queue.build(dest, order, expected+reports, args.jobs)
    require(checked == expected+reports, "combined report mismatch")
    print("Lean verified the band and reduced the global implication to its stated tests.")


if __name__ == "__main__":
    main()
