"""Compose an interval of rows with the 21 checked addresses.

Only a complete interval may emit a theorem without a residual input.
Generated source is a request for kernel evaluation. No Boolean result
is supplied by this script.
"""
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cover_segments as seg
import interval_replay as iv
from record_replay import require

DONE = frozenset([72, 1023, *range(1272, 1283), 1288, 1289, 1290, 1291,
                  1297, 1298, 1306, 1331])
NS = seg.NS + ".Pending"


def step(i):
    if i in DONE:
        return f"Segment.one ({i} : Address) (Combined.complete {i} (by decide +kernel))"
    return f"Segment.pair ({i} : Address) Checked.matrix{i} Checked.disk{i}"


def block(a, b, inputs):
    names = [f"leaf{i}" for i in range(a, b)]
    parts = [f"theorem leaf{i} : Segment {i} {i+1} :=\n  {step(i)}\n"
             for i in range(a, b)]
    name = seg.segment_name(a, b)
    tree = seg.balanced(names, "Segment.join")
    parts.append(f"theorem {name} : Segment {a} {b} :=\n  {tree}\n")
    text = seg.frame(inputs, "\n".join(parts), [name]).replace(seg.NS+".Assembly", NS)
    return "Pending"+seg.block_name(a, b), text


def terminal(lo, hi):
    groups = seg.split(lo, hi)
    tree = seg.balanced([seg.segment_name(a, b) for a, b in groups], "Segment.join")
    head = ["StripUnion"]+["Pending"+seg.block_name(a, b) for a, b in groups]
    body = f"theorem collected : Segment {lo} {hi} :=\n  {tree}\n"
    if (lo, hi) == (0, iv.WIDTH):
        body += "\ntheorem table : passed = true := Segment.full.mp collected\n"
    else:
        body += f"""
theorem table (other : ∀ i ∈ unverified Combined.selected,
    i.val < {lo} ∨ {hi} ≤ i.val → row i = true) : passed = true := by
  apply Combined.remaining.mpr
  intro i hi
  by_cases l : i.val < {lo}
  · exact other i hi (.inl l)
  by_cases r : i.val < {hi}
  · exact collected i (Nat.le_of_not_lt l) r
  exact other i hi (.inr (Nat.le_of_not_lt r))
"""
    return seg.frame(head, body, ["collected", "table"]).replace(seg.NS+".Assembly", NS)


def application(lo, hi):
    iv.bounds(lo, hi)
    given = proof = ""
    if (lo, hi) != (0, iv.WIDTH):
        given = f"""
    (other : ∀ i ∈ Concrete.unverified Concrete.Combined.selected,
      i.val < {lo} ∨ {hi} ≤ i.val → Concrete.row i = true)"""
        proof = " other"
    return f"""import CQC.PendingRows

noncomputable section
namespace MeasurementStatement
open Matrix CQC.Cover CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

theorem from_rows{given}
    (ρ : Joint) (h : ρ.PosSemidef) (ht : ρ.trace = 1)
    (Q₁ R₁ : unitaryGroup A ℂ) (Q₂ R₂ : unitaryGroup B ℂ)
    (ha : ∀ i j, Complex.normSq (((Q₁ : Matrix A A ℂ)ᴴ * (R₁ : Matrix A A ℂ)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq (((Q₂ : Matrix B B ℂ)ᴴ * (R₂ : Matrix B B ℂ)) i j) = 1/3) :
    information (table ρ Q₁ Q₂) + information (table ρ R₁ R₂) ≤
      entropy (positiveA h) + entropy (positiveB h) - entropy h :=
  CQC.Cover.Support.from_table (QA := Q₁) (RA := R₁) (QB := Q₂) (RB := R₂)
    (Concrete.Pending.table{proof}) ha hb h ht

end MeasurementStatement
#print axioms MeasurementStatement.from_rows
"""


def generate(rows, lo, hi):
    iv.bounds(lo, hi)
    require(len(rows) == iv.WIDTH and len({n for n, _ in rows}) == iv.WIDTH,
            "wrong number of records")
    for a, b in seg.split(lo, hi):
        inputs = ["StripUnion" if DONE.intersection(range(a, b)) else "RowIntervals"]
        for i in range(a, b):
            if i in DONE:
                continue
            for side in ("Matrix", "Disk"):
                name = iv.named(i, side)
                inputs.append(name)
                yield name, iv.decision(i, rows[i][0], side)
        yield block(a, b, inputs)
    yield "PendingRows", terminal(lo, hi)
    yield "PendingApplication", application(lo, hi)


def audit(rows, items, lo, hi):
    """Check address coverage and that each new proof uses its own input."""
    iv.bounds(lo, hi)
    todo = set(range(lo, hi)) - DONE
    desired = {(i, k) for i in todo for k in ("Matrix", "Disk")}
    seen, names, visits = set(), set(), []
    blocks = []
    for name, text in items:
        require(name not in names, "duplicate module "+name)
        names.add(name)
        test = re.fullmatch(r"Proof(Matrix|Disk)(\d{4})", name)
        group = re.fullmatch(r"PendingSegment(\d{4})To(\d{4})", name)
        if test:
            i, side = int(test[2]), test[1]
            require((i, side) in desired and name == iv.named(i, side), name)
            require(text == iv.decision(i, rows[i][0], side), "different input "+name)
            seen.add((i, side))
        elif group:
            a, b = map(int, group.groups())
            require(lo <= a < b <= min(a+16, hi), "block endpoints")
            actual = re.findall(r"^theorem leaf(\d+) : Segment (\d+) (\d+) :=\n  (.*)$",
                                text, re.M)
            require(len(actual) == b-a, "missing row "+name)
            for i, (n, start, stop, why) in enumerate(actual, a):
                require((int(n), int(start), int(stop)) == (i, i, i+1), "address")
                require(why == step(i), "wrong decision at "+str(i))
                visits.append(i)
            blocks.append((a, b))
        else:
            require(name in ("PendingRows", "PendingApplication"), name)
    require(seen == desired and visits == list(range(lo, hi)), "incomplete schedule")
    require(blocks == seg.split(lo, hi), "block schedule")
    require(items[-2:] == [("PendingRows", terminal(lo, hi)),
                           ("PendingApplication", application(lo, hi))], "terminal modules")
    require(("other :" in items[-1][1]) == ((lo, hi) != (0, iv.WIDTH)),
            "unexpected residual hypothesis")
    return len(todo), len(blocks)
