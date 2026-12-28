"""Generate and check Lean proofs for an interval of archived rows.

The lower address is included and the upper address is excluded.
This is a kernel computation. It does not read the output of an
external numerical checker. Large ranges may be very expensive.
"""
import argparse
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cap_replay
import run_table
from record_replay import require


NS = "CQC.Cover.Boxes.Recorded.Concrete.Checked"
WIDTH = 1753


def bounds(lo, hi):
    require(type(lo) is int and type(hi) is int and 0 <= lo < hi <= WIDTH,
            "choose a nonempty interval inside [0, 1753)")


def named(i, side):
    return f"Proof{side}{i:04d}"


def decision(i, tag, side):
    """Check the actual row at the given index. The label is checked by conversion."""
    bounds(i, i+1)
    require(re.fullmatch(r"r[BTU][0-9]{2}_[0-9]{4}", tag), "invalid record name")
    idx = f"({i} : Address)"
    if side == "Matrix":
        target = f"MatrixExecution.run {idx}"
        rewrite = ("  rw [MatrixExecution.correct]\n"
                   f"  change Enclose.Words.test {tag} (Enclose.Words.Archive.input {idx}) = true")
    else:
        require(side == "Disk", "unrecognized test")
        target = f"RowChecks.disk directions {idx}"
        rewrite = f"  change (directions {idx}).run {tag} = true"
    return f"""import CQC.RowIntervals

namespace {NS}
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

theorem {side.lower()}{i} : {target} = true := by
{rewrite}
  decide +kernel

end {NS}
#print axioms {NS}.{side.lower()}{i}
"""


def block(lo, hi, reuse):
    bounds(lo, hi)
    order = []
    lines = []
    for i in range(lo, hi):
        if i == 1272 and reuse:
            order.append("FirstRow")
            reason = "Segment.one (1272 : Address) First.row_ok"
        else:
            order.extend([named(i, "Matrix"), named(i, "Disk")])
            reason = f"Segment.pair ({i} : Address) matrix{i} disk{i}"
        lines.append(f"theorem entry{i} : Segment {i} {i+1} :=\n  {reason}\n")
    name = f"range{lo}to{hi}"

    def combine(a, b):
        if b == a+1:
            return f"entry{a}"
        mid = (a+b)//2
        return f"(Segment.join {combine(a, mid)} {combine(mid, b)})"

    lines.append(f"theorem {name} : Segment {lo} {hi} :=\n  {combine(lo, hi)}\n")
    return order, name, "\n".join(lines)


def package(names, declarations, theorem):
    imports = "".join(f"import CQC.{n}\n" for n in names)
    return f"""{imports}
namespace {NS}
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

{declarations}
end {NS}
#print axioms {NS}.{theorem}
"""


def generate(src, rows, lo, hi, reuse=True):
    """Generate small independent arithmetic proofs and a balanced assembly."""
    bounds(lo, hi)
    require(len(rows) == WIDTH, "wrong number of records")
    files = []

    def add(name, text):
        with (src/(name+".lean")).open("x") as out:
            out.write(text)
        files.append(name)

    if reuse and lo <= 1272 < hi:
        for module in ("MatrixU01At0001", "AddressU01At0001", "FirstRow"):
            add(module, (HERE/"CQC"/(module+".lean")).read_text())
    ranges = []
    for a in range(lo, hi, 16):
        b = min(hi, a+16)
        for i in range(a, b):
            if i == 1272 and reuse:
                continue
            for side in ("Matrix", "Disk"):
                add(named(i, side), decision(i, rows[i][0], side))
        deps, name, text = block(a, b, reuse)
        mod = f"Range{a:04d}To{b:04d}"
        add(mod, package(["RowIntervals"]+deps, text, name))
        ranges.append((mod, name))

    def combine(group):
        if len(group) == 1:
            return group[0][1]
        mid = len(group)//2
        return f"(Segment.join {combine(group[:mid])} {combine(group[mid:])})"

    if lo == 0 and hi == WIDTH:
        name = "all_passed"
        goal = "passed = true"
        reason = "Segment.full.mp "+combine(ranges)
    else:
        name = "verified_interval"
        goal = f"Segment {lo} {hi}"
        reason = combine(ranges)
    terminal = f"theorem {name} : {goal} :=\n  {reason}\n"
    add("IntervalConclusion", package([n for n, _ in ranges], terminal, name))
    require(len(set(files)) == len(files), "repeated module")
    return files


def append_interval(dest, order, lo, hi, recompute=False):
    src = dest/"CQC"
    rows = run_table.matrix_table.load(dest/"plans", src)
    require("RowIntervals" not in order, "repeated interval module")
    shutil.copyfile(HERE/"CQC/RowIntervals.lean", src/"RowIntervals.lean")
    order.append("RowIntervals")
    order.extend(generate(src, rows, lo, hi, not recompute))
    require(len(set(order)) == len(order), "repeated module across stages")


def append_states(dest, order):
    """Apply the pair and the archived proof at 1282 to physical states."""
    extra = ["MatrixU01At0011", "AddressU01At0011", "DiskPairU01_0011Front",
             "DiskPairU01_0011Back", "DiskPairU01_0011", "NextRow",
             "RowRegion", "ThreeRows"]
    for name in extra:
        f = name+".lean"
        require(name not in order and not (dest/"CQC"/f).exists(), "duplicate "+name)
        shutil.copyfile(HERE/"CQC"/f, dest/"CQC"/f)
        order.append(name)


def options(lo, hi, recompute, states, catalogue):
    bounds(lo, hi)
    require(not states or ((lo, hi) == (1272, 1274) and not recompute),
            "--states uses 1272 1274 with the existing proof at 1272")
    require(catalogue is None or states, "--catalogue requires --states")


def prepare(dest, lo, hi, recompute=False, states=False, catalogue=None):
    """Return the build order and the dependency reports for the published examples."""
    options(lo, hi, recompute, states, catalogue)
    if states:
        import physical_replay
        order, prefix = physical_replay.generate(dest, "table", catalogue)
    else:
        order = run_table.generate(dest)
        prefix = ((HERE/"rectangle-frame-axioms.txt").read_bytes() +
                  (HERE/"matrix-index-axioms.txt").read_bytes() + run_table.reports())
    append_interval(dest, order, lo, hi, recompute)
    expected = None
    if (lo, hi) == (1272, 1274) and not recompute:
        for name in ("ProofMatrix1273", "ProofDisk1273", "Range1272To1274", "IntervalConclusion"):
            source = name+".lean"
            require((dest/"CQC"/source).read_bytes() == (HERE/"CQC"/source).read_bytes(),
                    "regenerated proof differs from "+source)
        expected = prefix + (HERE/"interval-axioms.txt").read_bytes()
    if states:
        append_states(dest, order)
        expected += (HERE/"three-axioms.txt").read_bytes()
    return order, expected


def verify_end(dest, lo, hi, states, expected):
    raw = (dest/"reports.txt").read_bytes()
    if expected is not None:
        require(raw == expected, "published dependency reports differ")
    label = "all_passed" if lo == 0 and hi == WIDTH else "verified_interval"
    end = "CQC.Cover.Support.three_rectangles" if states else NS+"."+label
    report = raw.decode().splitlines()
    require(report and report[-1].startswith("'"+end+"' "), "missing final report")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="new output directory")
    p.add_argument("lo", type=int, help="first address")
    p.add_argument("hi", type=int, help="one past the last address")
    p.add_argument("--recompute", action="store_true",
                   help="use the general computations also for the first known row")
    p.add_argument("--states", action="store_true",
                   help="apply rows 1272, 1273 and 1282 to states of every rank")
    p.add_argument("--catalogue", type=Path,
                   help="reuse verified fixed-comparison sources for --states")
    p.add_argument("--generate-only", action="store_true")
    args = p.parse_args()
    options(args.lo, args.hi, args.recompute, args.states, args.catalogue)
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    catalogue = args.catalogue.resolve() if args.catalogue is not None else None
    order, expected = prepare(dest, args.lo, args.hi, args.recompute, args.states, catalogue)
    print("Prepared", len(order), "Lean modules. No new assertion has been checked yet.", flush=True)
    if args.generate_only:
        return
    cap_replay.run(dest, order, None)
    verify_end(dest, args.lo, args.hi, args.states, expected)
    print("Kernel checked addresses", args.lo, "through", args.hi-1, "inclusive.", flush=True)


if __name__ == "__main__":
    main()
