"""Turn a rectangular group of consecutive entries into a theorem in bits.

Splits are proposed in integer coordinates. Lean infers the region of each
leaf from its own archive address. Band.across and Band.above require exact
agreement at each boundary. An unsupported shape gives no declaration.
"""
from fractions import Fraction
from pathlib import Path

from cover_segments import NS, OLD
from interval_replay import bounds
from record_replay import require

HERE = Path(__file__).resolve().parent
UNIT = 100_000_000


def fraction(k):
    return str(Fraction(k, UNIT))


def decompose(boxes):
    """Return a bounding box and a proof expression, with no area-only step."""
    require(boxes, "empty rectangle")
    for box in boxes.values():
        require(len(box) == 4 and all(type(i) is int for i in box), "nonintegral edge")
        x, y, z, w = box
        require(0 <= x < y <= UNIT and 0 <= z < w < UNIT, "degenerate edge")

    def visit(keys):
        rows = [boxes[i] for i in keys]
        box = (min(r[0] for r in rows), max(r[1] for r in rows),
               min(r[2] for r in rows), max(r[3] for r in rows))
        if len(keys) == 1:
            return box, "tile"+str(keys[0])
        x, y, z, w = box
        require(sum((r-l)*(t-b) for l, r, b, t in rows) == (y-x)*(w-z),
                "area disagrees with bounding box")
        choices = []
        for k in (0, 2):
            for c in sorted({r[k] for r in rows}):
                left = [i for i in keys if boxes[i][k+1] <= c]
                right = [i for i in keys if boxes[i][k] >= c]
                if left and right and len(left)+len(right) == len(keys):
                    choices.append((abs(len(left)-len(right)), k, c, left, right))
        require(choices, "no whole cut through this group")
        _, axis, cut, first, second = min(choices)
        p, a = visit(first)
        q, b = visit(second)
        if axis == 0:
            require(p == (x, cut, z, w) and q == (cut, y, z, w), "horizontal gap")
            op = "across"
        else:
            require(p == (x, y, z, cut) and q == (x, y, cut, w), "vertical gap")
            op = "above"
        return box, f"(Band.{op} {a} {b})"

    return visit(sorted(boxes))


def expression(text, indent=2):
    """Wrap the balanced proof tree only between subexpressions."""
    result, line = [], " "*indent
    for word in text.split():
        if len(line)+len(word) > 96:
            result.append(line.rstrip())
            line = " "*(indent+2)
        line += word+" "
    return "\n".join(result+[line.rstrip()])


def source(rows, lo, hi):
    bounds(lo, hi)
    require(hi-lo <= 80, "split the group into bands of at most 80 entries")
    boxes = {i: rows[i][1]["box"] for i in range(lo, hi)}
    sizes, tree = decompose(boxes)
    addresses = sorted(set(boxes) | set(OLD))
    remaining = 1753-len(addresses)
    proofs = []
    for i in addresses:
        statement = (f"Assembly.rangeProof {i} (by decide) (by decide)"
                     if i in boxes else OLD[i])
        proofs.append(f"theorem ok{i} : row {i} = true :=\n  {statement}\n")
    steps = "\n".join(proofs)
    ids = ",".join(map(str, addresses))
    cases = " | ".join("rfl" for _ in addresses)
    reasons = "\n".join(f"  · exact ok{i}" for i in addresses)
    leaves = "\n".join(f"theorem tile{i} : Band {' '.join(map(str, b))} :=\n"
                        f"  Band.of_row {i} ok{i}\n" for i, b in boxes.items())
    x, y, z, w = map(fraction, sizes)
    a, b, c, d = sizes
    hypotheses = f"""(hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc ({x}) ({y}))
    (hz : largeMean Q R M ∈ Set.Icc ({z}) ({w}))"""
    coords = f"""  have h₁ : smallMean Q R M ∈ Set.Icc (Geometry.coord {a}) (Geometry.coord {b}) := by
    norm_num [Geometry.coord] at hx ⊢
    exact hx
  have h₂ : largeMean Q R M ∈ Set.Icc (Geometry.coord {c}) (Geometry.coord {d}) := by
    norm_num [Geometry.coord] at hz ⊢
    exact hz"""
    return f"""import CQC.ArchiveSegment
import CQC.ClosedSubcover

/-! A single closed rectangle, assembled in the two physical means.
The entry numbers also determine the exact residual set for the table. -/
noncomputable section
namespace {NS}.Strip
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

{steps}
def known : Finset Address := {{{ids}}}

theorem successful : ∀ i ∈ known, row i = true := by
  intro i hi
  simp only [known, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with {cases}
{reasons}

theorem count : (unverified known).card = {remaining} := by
  rw [residual_count]
  decide +kernel

theorem residual : passed = true ↔ ∀ i ∈ unverified known, row i = true :=
  residual_iff successful

{leaves}
theorem rectangle : Band {a} {b} {c} {d} :=
{expression(tree)}

variable {{Q R : Setting}} {{M : Mat AB}}

theorem classified {hypotheses} :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
{coords}
  exact rectangle.classified hp hs h₁ h₂

theorem relative {hypotheses} :
    Relative.regionalRate (1/400000000) Q R M /
        (1 + Relative.regionalRate (1/400000000) Q R M) * quantum M ≤ defect Q R M :=
  Relative.regional_bound Q R hs (by norm_num) (classified hp hs hx hz).1

theorem equality {hypotheses}
    (hpos : 0 < smallMean Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  have hz₀ := (mean_order Q R M).1.trans (mean_order Q R M).2
  have h : 0 < 1 - largeMean Q R M ^ 2 :=
    sub_pos.mpr ((pow_le_pow_left₀ hz₀ hz.2 2).trans_lt (by norm_num))
  apply Relative.product_of_rate hs _ (relative hp hs hx hz)
  unfold Relative.regionalRate
  positivity

end {NS}.Strip

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
variable {{QA RA : Matrix.unitaryGroup (Fin 2) ℂ}}
  {{QB RB : Matrix.unitaryGroup (Fin 3) ℂ}}
  {{M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}}

theorem closed_band
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hx : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc ({x}) ({y}))
    (hz : largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc ({z}) ({w})) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Concrete.Strip.classified (paired_frames ha hb) ⟨hm,ht⟩ hx hz).2.1

theorem from_residual
    (remaining : ∀ i ∈ Concrete.unverified Concrete.Strip.known, Concrete.row i = true)
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_table (Concrete.Strip.residual.mpr remaining) ha hb hm ht

end CQC.Cover.Support
#print axioms {NS}.Strip.successful
#print axioms {NS}.Strip.count
#print axioms {NS}.Strip.residual
#print axioms {NS}.Strip.rectangle
#print axioms {NS}.Strip.classified
#print axioms {NS}.Strip.relative
#print axioms {NS}.Strip.equality
#print axioms CQC.Cover.Support.closed_band
#print axioms CQC.Cover.Support.from_residual
"""


def generate(rows, lo, hi):
    yield "ClosedSubcover", (HERE/"CQC/ClosedSubcover.lean").read_text()
    yield "ClosedBand", source(rows, lo, hi)
