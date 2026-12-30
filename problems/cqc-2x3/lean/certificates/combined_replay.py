"""Build the 21 verified rows and their measurement theorem in Lean 4.

An optional interval asks for additional reductions. Even a single row
may be expensive. A generated plan alone proves no numerical assertion.
"""
from pathlib import Path
import argparse
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import band_release
import combined_map
import matrix_table
import proof_queue as q
import readout_replay
import remaining_rows as rem
from cap_replay import require, validate_report


def extension(extra=False):
    if extra:
        yield "Strip1274Disk"
        rows = [1275, 1276, 1277]
    else:
        yield from ("StripSplit", "StripLower", "StripUpper", "StripLeft", "StripRight")
        rows = [1278, 1279, 1280, 1281, 1289, 1290, 1291, 1306, 1331]
    for i in rows:
        # Address 1281 uses the disk theorem from the 12-row development.
        if i != 1281:
            yield f"Strip{i}Disk"
        yield f"Strip{i}Matrix"
        yield f"Strip{i}Row"
    if extra:
        yield from ("Strip1288Disk", "StripTen", "StripEleven", "StripTwelve")
    else:
        yield from ("StripAtlas", "StripRegion", "StripGroup", "StripUnion")


def include(dest, names, report, total):
    expected = (HERE/(report+"-axioms.txt")).read_bytes()
    parts = expected.splitlines(keepends=True)
    require(len(parts) == len(set(parts)) == total, "report count "+report)
    offset = 0
    for name in names:
        f = HERE/"CQC"/(name+".lean")
        count = len(re.findall(r"^#print axioms (\S+)$", f.read_text(), re.M))
        require(count > 0, "no reports for "+name)
        validate_report(f, b"".join(parts[offset:offset+count]).decode())
        q.keep(dest/"CQC"/f.name, f.read_bytes())
        offset += count
    require(offset == total, "report extent "+report)
    return expected


def extend(dest, cross, interval):
    order, known = band_release.restore(dest)
    known += include(dest, ["MeasurementStatement"], "measurement-statement", 4)
    order.append("MeasurementStatement")
    for extra, report, count in [(False, "combined", 99), (True, "parallel", 43)]:
        if extra and not cross:
            break
        group = list(extension(extra))
        known += include(dest, group, report, count)
        order.extend(group)
    require(len(order) == 54+14*cross and len(known.splitlines()) == 146+43*cross,
            "combined declarations")
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    combined_map.verify(rows)
    if interval is not None:
        items = list(rem.generate(rows, *interval))
        new, blocks = rem.audit(rows, items, *interval)
        for name, body in items:
            q.keep(dest/"CQC"/(name+".lean"), body.encode())
            order.append(name)
        print(f"Requested {new} additional rows, {2*new} decisions and {blocks} blocks.",
              flush=True)
    return order, known


def record(dest, order, reports, cross, interval):
    graph = q.sources(dest/"CQC", order)
    q.keep(dest/"expected.txt", reports)
    data = dict(order=order, reports=q.digest(dest/"expected.txt"), sources=graph,
                cross=cross, interval=interval)
    q.keep(dest/"combined.json", q.encode(data))


def prepare(dest, catalogue, cross, interval):
    order, known = readout_replay.prepare(dest, True, catalogue)
    more, extra = extend(dest, cross, interval)
    order += more
    known += extra
    require(len(known.splitlines()) == 6410+43*cross, "prior report count")
    record(dest, order, known, cross, interval)
    return order, known


def resume(dest):
    """Recheck the saved order, sources and reports for this trusted local run."""
    info = json.loads((dest/"combined.json").read_bytes())
    order = info["order"]
    known = (dest/"expected.txt").read_bytes()
    interval = info["interval"]
    if interval is not None:
        rem.iv.bounds(*interval)
    record(dest, order, known, info["cross"], interval)
    return order, known, interval


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="fresh output path, or same build with --resume")
    p.add_argument("--catalogue", type=Path, help="reuse digest-checked comparison sources")
    p.add_argument("--cross-check", action="store_true", help="include 14 overlapping proofs")
    p.add_argument("--interval", type=int, nargs=2, metavar=("LO", "HI"),
                   help="also certify LO through HI-1, reusing the 21 completed rows")
    p.add_argument("--jobs", type=int, default=1, help="maximum simultaneous Lean processes")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--resume", action="store_true", help="reuse this local run and its options")
    mode.add_argument("--generate-only", action="store_true", help="write the sources without Lean")
    args = p.parse_args()
    dest = args.directory.resolve()
    require(args.jobs > 0, "positive job count")
    if args.resume:
        if args.catalogue or args.cross_check or args.interval:
            p.error("--resume uses the selection saved in the build directory")
        order, known, interval = resume(dest)
    else:
        interval = args.interval
        if interval:
            rem.iv.bounds(*interval)
        catalogue = args.catalogue.resolve() if args.catalogue else None
        dest.mkdir(parents=True, exist_ok=False)
        order, known = prepare(dest, catalogue, args.cross_check, interval)
    print(f"Prepared {len(order)} modules with {len(known.splitlines())} published reports.",
          flush=True)
    if args.generate_only:
        print("No kernel checks were run.")
        return
    result = q.build(dest, order, known, args.jobs)
    if interval:
        require(result.startswith(known) and
                result.splitlines()[-1].startswith(b"'MeasurementStatement.from_rows' "),
                "missing interval application")
    else:
        require(result == known, "changed declaration reports")
    if interval == [0, rem.iv.WIDTH]:
        print("Lean checked the full interval and the unrestricted measurement inequality.")
    else:
        print("The 21-row region is verified. The global theorem still has a finite hypothesis.")


if __name__ == "__main__":
    main()
