"""Compose Lean proofs for a half-open interval of archived addresses.

The arithmetic always refers to the same Fin 1753 input on both sides.
Seven rows already have proofs. The segment construction reuses them,
and each other leaf requires two explicit theorems. Only a full interval
produces the unrestricted conclusion. No checker output is a proof input.
"""
import re

import interval_replay as iv
from record_replay import require

NS = "CQC.Cover.Boxes.Recorded.Concrete"
OLD = {
    72: "checked72",
    1023: "checked1023",
    1272: "First.row_ok",
    1273: "(Checked.verified_interval 1273 (by decide) (by decide))",
    1282: "Next.row_ok",
    1297: "checked1297",
    1298: "checked1298",
}


def record(i):
    """Name of a previously proved row or of the two decisions needed now."""
    if i in OLD:
        return f"Segment.one ({i} : Address) {OLD[i]}"
    return f"Segment.pair ({i} : Address) Checked.matrix{i} Checked.disk{i}"


def balanced(xs, join):
    require(len(xs) > 0, "empty proof tree")
    if len(xs) == 1:
        return xs[0]
    k = len(xs)//2
    return f"({join} {balanced(xs[:k], join)} {balanced(xs[k:], join)})"


def segment_name(a, b):
    return f"block{a:04d}to{b:04d}"


def segment(a, b):
    iv.bounds(a, b)
    require(b - a <= 16, "maximum block length is 16")
    steps = [f"theorem leaf{i} : Segment {i} {i+1} :=\n  {record(i)}\n" for i in range(a, b)]
    name = segment_name(a, b)
    expr = balanced([f"leaf{i}" for i in range(a, b)], "Segment.join")
    steps.append(f"theorem {name} : Segment {a} {b} :=\n  {expr}\n")
    return name, "\n".join(steps)


def frame(imports, body, reports):
    require(len(imports) == len(set(imports)) and imports, "invalid imports")
    require(len(reports) == len(set(reports)) and reports, "invalid reports")
    return "".join("import CQC."+n+"\n" for n in imports)+f"""
noncomputable section
namespace {NS}.Assembly
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

{body.rstrip()}

end {NS}.Assembly
"""+"".join(f"#print axioms {NS}.Assembly.{r}\n" for r in reports)


def block_name(a, b):
    return f"Segment{a:04d}To{b:04d}"


def split(lo, hi):
    iv.bounds(lo, hi)
    return [(a, min(a+16, hi)) for a in range(lo, hi, 16)]


def terminal(lo, hi):
    groups = split(lo, hi)
    rows = [segment_name(a, b) for a, b in groups]
    term = balanced(rows, "Segment.join")
    label = "rangeProof"
    body = f"theorem {label} : Segment {lo} {hi} :=\n  {term}\n"
    reports = [label]
    if (lo, hi) == (0, iv.WIDTH):
        body += "\ntheorem table : passed = true := Segment.full.mp rangeProof\n"
        reports.append("table")
    else:
        body += f"""
theorem remaining :
    passed = true ↔ ∀ i : Address, i.val < {lo} ∨ {hi} ≤ i.val → row i = true :=
  Segment.remaining rangeProof
"""
        reports.append("remaining")
    return frame([block_name(a, b) for a, b in groups], body, reports)


def complete_application():
    """Deliberately emitted only for a full proof of the 1,753 addresses."""
    return """import CQC.ArchiveSegment

noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Entropy CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem complete_classification {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  classified_from_table Concrete.Assembly.table hp hs

theorem complete_relative {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_table Concrete.Assembly.table hp hs

end CQC.Cover.Application

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem complete_bits
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_table Concrete.Assembly.table ha hb hm ht

end CQC.Cover.Support
#print axioms CQC.Cover.Application.complete_classification
#print axioms CQC.Cover.Application.complete_relative
#print axioms CQC.Cover.Support.complete_bits
"""


def generate(rows, lo, hi):
    """Yield (module, source) in dependency order. Start after SevenRows."""
    iv.bounds(lo, hi)
    require(len(rows) == iv.WIDTH, "wrong length")
    labels = [r[0] for r in rows]
    require(len(labels) == len(set(labels)) and
            all(re.fullmatch(r"r[BTU][0-9]{2}_[0-9]{4}", n) for n in labels), "labels")
    for a, b in split(lo, hi):
        imports = ["SevenRows", "RowIntervals"]
        for i in range(a, b):
            if i not in OLD:
                for side in ("Matrix", "Disk"):
                    n = iv.named(i, side)
                    imports.append(n)
                    yield n, iv.decision(i, labels[i], side)
        name, body = segment(a, b)
        yield block_name(a, b), frame(imports, body, [name])
    yield "ArchiveSegment", terminal(lo, hi)
    if (lo, hi) == (0, iv.WIDTH):
        yield "CompleteApplication", complete_application()
