import CQC.Strip1280Matrix
import CQC.Strip1280Disk
import CQC.SevenRows

/-! Both archived tests and their physical consequences at entry 1280. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem checked1280 : row 1280 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix1280, disk1280⟩

theorem at1280 {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (0/100) (4/100))
    (hz : largeMean Q R M ∈ Set.Icc (52/160) (56/160)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) := by
  refine classified_at_row 1280 checked1280 hp hs ?_
  rw [show Index.entry 1280 = rU01_0009 from rfl]
  change smallMean Q R M ∈ Set.Icc (Geometry.coord 0) (Geometry.coord 4000000) ∧
    largeMean Q R M ∈ Set.Icc (Geometry.coord 32500000) (Geometry.coord 35000000)
  norm_num [Geometry.coord] at hx hz ⊢
  exact ⟨hx,hz⟩

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.checked1280
#print axioms CQC.Cover.Boxes.Recorded.Concrete.at1280
