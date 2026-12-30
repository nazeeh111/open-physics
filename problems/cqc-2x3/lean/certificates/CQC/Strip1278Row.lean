import CQC.Strip1278Matrix
import CQC.Strip1278Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1278. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1278 : row 1278 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1278, disk1278⟩

theorem at1278 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (24/80) (25/80)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1278 checked1278 hp hs ?_
  rw [show Index.entry 1278 = rU01_0007 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 30000000) (Geometry.coord 31250000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1278
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1278
