import CQC.Strip1276Matrix
import CQC.Strip1276Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1276. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1276 : row 1276 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1276, disk1276⟩

theorem at1276 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (22/80) (23/80)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1276 checked1276 hp hs ?_
  rw [show Index.entry 1276 = rU01_0005 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 27500000) (Geometry.coord 28750000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1276
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1276
