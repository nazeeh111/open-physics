import CQC.PlaneTable
import CQC.PlaneDiscard
import CQC.PlaneSector

/-! The planar lower bound for the actual quantum mutual information
deficit. No entropy or probability comparison remains a hypothesis.
The two qutrit bases may coincide. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Entropy CQC.Cover.Plane
open scoped Matrix ComplexOrder

def ensemble {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hs : State M) :
    Hidden.ClosedLaw B (pol X (redA M)) (pol Z (redA M)) (side X Z (redA M)) where
  p := weights Y M
  u := scores X Y M
  v := scores Z Y M
  w := other X Z Y M
  pos := fun j => mass_nonneg (condA_psd Y hs.1 j)
  mass := weights_sum Y hs
  first := pol_sum X Y hs
  second := pol_sum Z Y hs
  third := side_sum hp Y hs
  ball := fun j => ball hp (condA_psd Y hs.1 j)

theorem circle {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hs : State M) (j : B) :
    scores X Y M j ^ 2 + scores Z Y M j ^ 2 ≤ 1 := by
  have h := (ensemble hp Y hs).ball j
  change scores X Y M j ^ 2 + scores Z Y M j ^ 2 + other X Z Y M j ^ 2 ≤ 1 at h
  linarith only [h,sq_nonneg (other X Z Y M j)]

theorem phi_eq (x z : ℝ) :
    phi x z = Hidden.energy (x^2+z^2)/2 - Hidden.energy (x^2)/2 - Hidden.energy (z^2)/2 := by
  rw [phi,scalar x,scalar z]
  ring

theorem split (p u v : B → ℝ) (x z : ℝ) :
    (∑ j, p j * phi (u j) (v j)) - phi x z =
    Hidden.holevo p (fun j => u j^2+v j^2) (x^2+z^2) -
      Hidden.holevo p (fun j => u j^2) (x^2) - Hidden.holevo p (fun j => v j^2) (z^2) := by
  simp only [phi_eq,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,Hidden.holevo]
  ring

theorem projection {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B)
    {M : Mat AB} (hs : State M) :
    (∑ j, weights Y M j * phi (scores X Y M j) (scores Z Y M j)) -
      phi (pol X (redA M)) (pol Z (redA M)) ≤
      Real.log 2 * (Fair.ensembleInfo Y M - Fair.info X Y M - Fair.info Z Y M) := by
  have a := table_info ⟨X,Y⟩ hs
  have b := table_info ⟨Z,Y⟩ hs
  dsimp only at a b
  rw [split,mul_sub,mul_sub,block_info hp Y hs,a,b]
  exact sub_le_sub (sub_le_sub (Hidden.forget_third (ensemble hp Y hs)) le_rfl) le_rfl

theorem plain {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hs : State M) :
    (∑ j, weights Q.second M j * phi (scores Q.first Q.second M j)
        (scores R.first Q.second M j)) -
      phi (pol Q.first (redA M)) (pol R.first (redA M)) ≤
      Real.log 2 * defect Q R M := by
  refine (projection hp Q.second hs).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  change _ ≤ quantum M - (Fair.info Q.first Q.second M + Fair.info R.first R.second M)
  linarith only [Fair.label_bound hs R, Fair.crossed_bound hs R.first Q.second]

end CQC.Cover.Physical.Bloch
