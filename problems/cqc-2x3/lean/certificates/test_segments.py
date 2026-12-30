"""Check the generator against real input and deliberate coverage errors.

The small Lean fixture exercises interruption and change detection. Its two
inputs are packed pivot words from the archive. The larger tests inspect
source and never report numerical success for a generated row.
"""
from pathlib import Path
import argparse
import os
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import additional_checks
import closed_band
import cover_segments as seg
import matrix_table
import proof_queue as q
import run_table
from record_replay import require
from segment_replay import validate_plan


def rejects(f, reason):
    try:
        f()
    except (ValueError, RuntimeError) as e:
        require(reason in str(e), f"unexpected rejection {e}")
    else:
        raise ValueError("accepted an invalid input: "+reason)


def inspect(rows):
    def check(a, b):
        items = list(seg.generate(rows, a, b))
        return validate_plan(rows, items, a, b)

    for lo, hi in [(1, 0), (0, 0), (-1, 1), (1, 1754), (True, 2)]:
        rejects(lambda: check(lo, hi), "nonempty interval")
    for lo, hi, expected in [(0, 1, (1, 1)), (1752, 1753, (1, 1)), (72, 73, (0, 1)),
                             (1272, 1274, (0, 1)), (1265, 1283, (15, 2)),
                             (0, 1753, (1746, 110))]:
        require(check(lo, hi) == expected, "wrong coverage")

    lo, hi = 1272, 1276
    items = list(seg.generate(rows, lo, hi))

    def fail(changed, explanation):
        rejects(lambda: validate_plan(rows, changed, lo, hi), explanation)

    fail(items[:-1], "interval conclusion")
    fail(items[1:], "missing decision")
    fail([items[0], *items], "repeated module")
    fail([(n, t.replace("1274 Checked.disk1274", "1274 Checked.disk1275")) for n, t in items],
         "mismatched pair")
    fail([(n, t.replace("rU01_0003", "rU01_0004")) for n, t in items],
         "modified decision")
    fail([(n, t.replace("Segment 1275 1276", "Segment 1275 1277")) for n, t in items],
         "leaf address")
    fail(items+[("CompleteApplication", seg.complete_application())], "partial segment")
    # The whole box, both sides of a shared edge, and an incomplete union.
    for lo, hi, correct in [(1297, 1299, (4000000, 8000000, 35000000, 40000000)),
                            (1275, 1282, (0, 4000000, 26250000, 36250000)),
                            (1272, 1303, (0, 8000000, 25000000, 50000000)),
                            (1272, 1352, (0, 16000000, 25000000, 50000000))]:
        box, tree = closed_band.decompose({i: rows[i][1]["box"] for i in range(lo, hi)})
        require(box == correct and tree.count("tile") == hi-lo and
                tree.count("Band.") == hi-lo-1, "geometry")
        require("theorem closed_band" in closed_band.source(rows, lo, hi), "no application")
    rejects(lambda: closed_band.source(rows, 1272, 1274), "area disagrees")
    rejects(lambda: closed_band.decompose({1: (0, 1, 4, 4)}), "degenerate")
    # Equal total area can conceal a hole balanced by an overlap.
    rejects(lambda: closed_band.decompose({1: (0, 2, 1, 3), 2: (1, 3, 2, 4),
                                          3: (0, 1, 3, 4)}), "no whole cut")
    pieces = {"Matrix": [1275, 1276], "Disk": [1276, 1277]}
    sets = additional_checks.selection(1297, 1299, pieces)
    require(len(sets["Disk"] & sets["Matrix"]) == 8, "unpaired test counted")
    more = dict(additional_checks.generate(rows, 1297, 1299, pieces))
    require(len(more) == 5 and "(unverified finished).card = 1745" in more["Progress"],
            "wrong combined target")
    for bad in ([1275, 1275], [1272], [1298], [1300, 1290]):
        rejects(lambda: additional_checks.selection(1297, 1299, {"Matrix": bad, "Disk": []}),
                "distinct")
    for bad in ([True], [1753], [-1], ["1275"]):
        rejects(lambda: additional_checks.selection(1297, 1299, {"Matrix": [], "Disk": bad}),
                "address range")
    print("The plan contains 1,753 addresses, 7 reused proofs, 3,492 decisions and "
          "110 blocks. Invalid and incomplete plans were rejected. No row was evaluated.")


def exercise(dest, rows):
    # This tiny build imports only Init. It needs no saved CQC artifacts.
    empty = dest/"empty"
    empty.mkdir()
    a, b = rows[1275][1]["tree"]
    w, v = matrix_table.word(a), matrix_table.word(b)
    low, high = int(w, 16) % 65536, int(v, 16) % 65536
    require(low == 0x3142 and high == 0x6257, "unexpected low digits")
    order = ["TrialA", "TrialB", "TrialPair"]
    def make(d, wrong=False):
        src = d/"CQC"
        src.mkdir(parents=True)
        for tag, word, test in [("A", w, low + int(wrong)), ("B", v, high)]:
            (src/f"Trial{tag}.lean").write_text(f"""import Init
namespace Trial
def word{tag} : Nat := {word}
theorem check{tag} : word{tag} % 65536 = {test} := by decide +kernel
end Trial
#print axioms Trial.check{tag}
""")
        (src/"TrialPair.lean").write_text(f"""import CQC.TrialA
import CQC.TrialB
namespace Trial
theorem pair : wordA % 65536 = {low} ∧ wordB % 65536 = {high} := ⟨checkA,checkB⟩
end Trial
#print axioms Trial.pair
""")

    def run(d):
        return q.build(d, order, b"", 2, empty)

    bad = dest/"mistake"
    make(bad, True)
    rejects(lambda: run(bad), "Lean rejected TrialA")
    require(not (bad/"ok/TrialA.json").exists(), "an error left a receipt")
    good = dest/"trial"
    make(good)
    rejects(lambda: q.sources(good/"CQC", order[::-1]), "out of order")
    expected = run(good)
    require(len(expected.splitlines()) == 3 and run(good) == expected, "resume")
    for f, why in [("log/TrialA.txt", "declaration count"), ("lib/CQC/TrialA.olean", "changed"),
                   ("ok/TrialPair.json", "changed"), ("CQC/TrialB.lean", "changed")]:
        p = good/f
        saved = p.read_bytes()
        try:
            p.write_bytes(saved+b"!")
            rejects(lambda: run(good), why)
        finally:
            p.write_bytes(saved)
    # Model an interrupted run. No receipt means no reuse of the orphaned object.
    os.replace(good/"ok/TrialPair.json", good/"first-receipt.json")
    require(run(good) == expected, "recovery")
    print("Lean rejected the changed digit. Restart, damaged inputs and recovery passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new test directory")
    args = parser.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    run_table.generate(dest)
    rows = matrix_table.load(dest/"plans", dest/"CQC")
    inspect(rows)
    exercise(dest, rows)


if __name__ == "__main__":
    main()
