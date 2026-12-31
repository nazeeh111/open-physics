import CQC.ProofMatrix1299
import CQC.ProofDisk1299
import CQC.ClosedSubcover

noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Tile1299
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000

theorem pairedTests : row 1299 = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨Checked.matrix1299, Checked.disk1299⟩

theorem cover : Band 4000000 8000000 40000000 42500000 :=
  Band.of_row 1299 pairedTests

theorem relative {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ∈ Set.Icc (1/25) (2/25))
    (hz : largeMean Q R M ∈ Set.Icc (2/5) (17/40)) :
    1311/400000000001311 * quantum M ≤ defect Q R M := by
  have x : smallMean Q R M ∈ Set.Icc (Geometry.coord 4000000) (Geometry.coord 8000000) := by
    norm_num [Geometry.coord] at hx ⊢
    exact hx
  have z : largeMean Q R M ∈ Set.Icc (Geometry.coord 40000000) (Geometry.coord 42500000) := by
    norm_num [Geometry.coord] at hz ⊢
    exact hz
  have h := cover.information hp hs x z (by norm_num : (0:ℝ) ≤ 1/25)
    (by norm_num : (17:ℝ)/40 ≤ 1) hx.1 hz.2
  norm_num at h ⊢
  exact h

end CQC.Cover.Boxes.Recorded.Concrete.Tile1299
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Tile1299.pairedTests
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Tile1299.cover
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Tile1299.relative
