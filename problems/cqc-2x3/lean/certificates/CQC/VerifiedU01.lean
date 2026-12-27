import CQC.RectangleWitness
import CQC.DiskUProved
import CQC.MatrixU01At0001

/-! The complete recorded trial on the first unrestricted rectangle.
No assumption on any of the other 1,752 records occurs here. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.U01
open CQC.Cover.Application CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def witness : Witness :=
  ⟨.unrestricted Enclose.ReplayU01_0001.tree, .cells Sweep.uFront Sweep.uBack⟩

theorem accepted : Witness.test rU01_0001 witness = true := by
  simp only [Witness.test,witness,Enclose.check,DiskPlan.verify,Bool.and_eq_true,
    decide_eq_true_eq,Sweep.Cell.cached_eq]
  have hn : rU01_0001.kind ≠ .tail := by decide +kernel
  rw [if_neg hn]
  exact ⟨⟨rfl,Enclose.ReplayU01_0001.complete⟩,Sweep.uBack_pass,Sweep.uFront_pass⟩

theorem verified : rU01_0001.Verified := by
  refine Witness.sufficient ?_ ?_ ?_ ?_ accepted
  · decide +kernel
  · exact Sweep.uRows
  · decide +kernel
  · decide +kernel

variable {Q R : Setting} {M : Mat AB}

theorem coordinates (hx : smallMean Q R M ≤ 1/100)
    (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    rU01_0001.Covers Q R M := by
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 1000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 36875000) (Geometry.coord 37500000)
  rw [show Geometry.coord 0 = 0 by norm_num [Geometry.coord],
      show Geometry.coord 1000000 = 1/100 by norm_num [Geometry.coord],
      show Geometry.coord 36875000 = 59/160 by norm_num [Geometry.coord],
      show Geometry.coord 37500000 = 3/8 by norm_num [Geometry.coord]]
  exact ⟨⟨(mean_order Q R M).1,hx⟩,hz⟩

theorem regional (atoms : AtomTests) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 1/100) (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  Entry.classified atoms verified hp hs (coordinates hx hz)

theorem quantitative (atoms : AtomTests) (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Ioc 0 (1/100))
    (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  Entry.quantitative atoms verified hp hs (coordinates hx.2 hz) hx.1

end CQC.Cover.Boxes.Recorded.U01
#print axioms CQC.Cover.Boxes.Recorded.U01.accepted
#print axioms CQC.Cover.Boxes.Recorded.U01.verified
#print axioms CQC.Cover.Boxes.Recorded.U01.coordinates
#print axioms CQC.Cover.Boxes.Recorded.U01.regional
#print axioms CQC.Cover.Boxes.Recorded.U01.quantitative
