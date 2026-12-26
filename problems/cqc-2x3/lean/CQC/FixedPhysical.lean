import CQC.FixedTangent
import CQC.TestDecomposition

/-! The first data-processing loss, with the scalar fixed-coordinate
correction. This estimate uses only the two qubit bases. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open CQC.Cover.Plane CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem cheap_gap {Q R : Setting} (hp : unbiased Q.first R.first) {M : Mat AB}
    (hi : Interior M) :
    labelCost R M - 107/500*variance (bornTable Q M) ≤ 2*Real.log 2 * defect Q R M := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hd : pol Q.first (redA M)^2+pol R.first (redA M)^2 < 1 := by
    rw [pol_eq,pol_eq]
    exact open_disk hi.2.2.1 ((redA_trace _).trans hi.2.1) hp
  have h := Fixed.average hd (weights Q.second M) (scores Q.first Q.second M)
    (scores R.first Q.second M) (ensemble hp Q.second hs).pos (weights_sum _ hs)
    (pol_sum _ _ hs) (pol_sum _ _ hs) (circle hp Q.second hs)
  rw [variance_form,sub_eq_add_neg]
  exact (add_le_add le_rfl h).trans (first_estimate hp hs hi.1)

end CQC.Cover.Physical.Bloch
