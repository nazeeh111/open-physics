import CQC.Strip1290Matrix
import CQC.Strip1290Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1290. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1290 : row 1290 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1290, disk1290⟩

theorem at1290 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (2/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (58/160) (60/160)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1290 checked1290 hp hs ?_
  rw [show Index.entry 1290 = rU01_0019 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 2000000) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 36250000) (Geometry.coord 37500000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1290
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1290
