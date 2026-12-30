import CQC.Strip1279Matrix
import CQC.Strip1279Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1279. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1279 : row 1279 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1279, disk1279⟩

theorem at1279 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (25/80) (26/80)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1279 checked1279 hp hs ?_
  rw [show Index.entry 1279 = rU01_0008 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 31250000) (Geometry.coord 32500000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1279
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1279
