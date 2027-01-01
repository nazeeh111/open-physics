"""Prepare and check all 26 rows of the enlarged region.

The address interval [1292,1297) is generated from the original input table.
All ten decisions are Lean kernel reductions. The script supplies no
statement about a numerical result to the Lean environment.
"""
from pathlib import Path
import argparse
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import combined_replay as combined
import filled_map
import matrix_table
import proof_queue as q
import readout_replay
import remaining_rows
from cap_replay import require, validate_report

INTERVAL = [1292, 1297]
APPLICATION = ["FilledGeometry", "FilledRegion"]


def reports(dest, pairs):
    """Match the 14 outputs of the requested interval with their exact sources."""
    saved = (HERE/"five-axioms.txt").read_bytes()
    lines = saved.splitlines(keepends=True)
    require(len(pairs) == 13 and len(lines) == len(set(lines)) == 14, "interval extent")
    start = 0
    for name, text in pairs:
        source = dest/"CQC"/(name+".lean")
        require(source.read_bytes() == text.encode(), "wrong interval source "+name)
        count = len(re.findall(r"^#print axioms (\S+)$", text, re.M))
        require(count > 0, name)
        validate_report(source, b"".join(lines[start:start+count]).decode())
        start += count
    require(start == len(lines), "interval reports")
    return saved


def record(dest, order, known):
    """Bind the schedule to its sources, reports, selected addresses and map."""
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    filled_map.verify(rows)
    proposed = list(remaining_rows.generate(rows, *INTERVAL))
    require(remaining_rows.audit(rows, proposed, *INTERVAL) == (5, 1), "five rows")
    extra = [k for k, _ in proposed]
    require(len(order) == 788 and order[773:] == extra+APPLICATION, "module schedule")
    suffix = reports(dest, proposed)
    suffix += combined.include(dest, APPLICATION, "filled", 14)
    require(len(known.splitlines()) == 6410, "preceding reports")
    combined_text = known+suffix
    require(len(combined_text.splitlines()) == 6438, "total reports")
    graph = q.sources(dest/"CQC", order)
    q.keep(dest/"earlier.txt", known)
    q.keep(dest/"expected.txt", combined_text)
    metadata = dict(order=order, sources=graph, addresses=sorted(filled_map.DONE),
                    reports=q.digest(dest/"expected.txt"))
    q.keep(dest/"filled.json", q.encode(metadata))
    return order, combined_text


def prepare(dest, catalogue):
    order, known = readout_replay.prepare(dest, True, catalogue)
    more, extra = combined.extend(dest, False, INTERVAL)
    return record(dest, order+more+APPLICATION, known+extra)


def resume(dest):
    data = json.loads((dest/"filled.json").read_bytes())
    return record(dest, data["order"], (dest/"earlier.txt").read_bytes())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new build directory, or previous with --resume")
    p.add_argument("--catalogue", type=Path, help="reuse the checked comparison source catalogue")
    p.add_argument("--jobs", type=int, default=1, help="maximum number of Lean processes")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--resume", action="store_true", help="continue a trusted local run")
    mode.add_argument("--generate-only", action="store_true", help="write sources without Lean")
    args = p.parse_args()
    dest = args.directory.resolve()
    if args.jobs < 1 or (args.resume and args.catalogue):
        p.error("use a positive job count and supply a catalogue only on the first invocation")
    if args.resume:
        order, expected = resume(dest)
    else:
        dest.mkdir(parents=True, exist_ok=False)
        catalogue = args.catalogue.resolve() if args.catalogue else None
        order, expected = prepare(dest, catalogue)
    print("Prepared 788 modules and 6,438 expected reports.", flush=True)
    if args.generate_only:
        print("No kernel checks were run.")
        return
    actual = q.build(dest, order, expected, args.jobs)
    require(actual == expected, "different reports")
    print("Verified this 26-row component. See Hosted.md for the larger joint proof.")


if __name__ == "__main__":
    main()
