import CQC.Cross
import CQC.Record

/-! Ensemble data processing after removing a conditional X bias. -/

noncomputable section
namespace CQC.Entropy
open Finset Pinch
open scoped InnerProductSpace Classical

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J A S : Type*} [Fintype J] [Fintype A] [Fintype S]

/-- The gain in the conditional entropy covers the information in X.
Each label may use a different unbiased basis. -/
theorem entropy_balance (X : Basis2 F) {w : J → A → F}
    (hw : ∀ j, Orthonormal ℂ (w j)) (V : J → Basis2 F)
    (hV : ∀ j i a, ‖⟪X i,V j a⟫_ℂ‖^2 = 1/2)
    {u : J → A → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hf : ∀ i, avgDiag X w u i = 1/2) :
    mutualBits (table X w u) ≤ conditionalBits (fun j => born (V j) (w j) (u j)) -
      conditionalBits u := by
  let p := fun a : J × Fin 2 => table X w u a.1 a.2
  let m := fun j => born (V j) (w j) (u j)
  have h1 : firstMarg m = firstMarg u := by
    funext j
    exact born_sum (V j) (hw j) (u j)
  have h2 : ∀ j i, born X (V j) (m j) i = independent p (j,i) := by
    intro j i
    have he : grid p = table X w u := rfl
    rw [independent,he,table_first X hw]
    change born X (V j) (m j) i = firstMarg u j * avgDiag X w u i
    rw [hf,← h1]
    simp only [born,hV,← sum_mul,firstMarg]
  have h : classicalD p (independent p) ≤ ∑ j, (entropy (m j) - entropy (u j)) := by
    unfold classicalD
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun j _ => ?_
    have hs : Supported (w j) (V j) (u j) (m j) := by
      intro a k ha hk
      exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hu j a) (Ne.symm ha))
        (sq_pos_of_pos (norm_pos_iff.mpr hk)))
        (single_le_sum (f := fun a => u j a * ‖⟪V j k,w j a⟫_ℂ‖^2)
          (fun a _ => mul_nonneg (hu j a) (sq_nonneg _)) (mem_univ a))
    have h3 := measurement_dpi X (hw j) (V j) (hu j)
      (born_nonneg (V j) (w j) (hu j)) hs
    rw [relative_pinching] at h3
    unfold classicalD at h3
    change (∑ i, born X (w j) (u j) i * (Real.log (born X (w j) (u j) i) -
        Real.log (born X (V j) (m j) i))) ≤ entropy (m j) - entropy (u j) at h3
    simp_rw [h2] at h3
    exact h3
  rw [joint_relative (p := p) (fun a => born_nonneg X (w a.1) (hu a.1) a.2),
    sum_sub_distrib] at h
  change information (table X w u) ≤ _ at h
  change mutualBits (table X w u) ≤ conditionalBits m - conditionalBits u
  unfold mutualBits conditionalBits
  rw [h1,sub_sub_sub_cancel_right,← sub_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem balanced_ensemble (X Z : Basis2 F) (S₁ : OrthonormalBasis S ℂ F)
    {w : J → A → F} (hw : ∀ j, Orthonormal ℂ (w j))
    {u : J → A → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hf : ∀ i, avgDiag X w u i = 1/2)
    (V : J → Basis2 F) (hV : ∀ j i a, ‖⟪X i,V j a⟫_ℂ‖^2 = 1/2)
    (hz : table Z (fun j a => V j a) (fun j => born (V j) (w j) (u j)) = table Z w u)
    (hs : avgDiag S₁ (fun j a => V j a) (fun j => born (V j) (w j) (u j)) =
      avgDiag S₁ w u) :
    mutualBits (table X w u) + mutualBits (table Z w u) ≤
      bits (avgDiag S₁ w u) - conditionalBits u := by
  have h1 := entropy_balance X hw V hV hu hf
  have h2 := holevo Z S₁ (u := fun j a => V j a) (fun j => (V j).orthonormal)
    (l := fun j => born (V j) (w j) (u j)) (fun j => born_nonneg (V j) (w j) (hu j))
  rw [hz, hs] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

end CQC.Entropy
