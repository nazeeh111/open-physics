import CQC.Strip1289Matrix
import CQC.Strip1289Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1289. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1289 : row 1289 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1289, disk1289⟩

theorem at1289 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (2/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (1/4) (21/80)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1289 checked1289 hp hs ?_
  rw [show Index.entry 1289 = rU01_0018 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 2000000) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 25000000) (Geometry.coord 26250000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1289
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1289
