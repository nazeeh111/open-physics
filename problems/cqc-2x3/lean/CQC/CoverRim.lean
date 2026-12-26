import CQC.HiddenClosed

/-! At a saturated mean every column of positive mass has the same projection. -/

noncomputable section
namespace CQC.Cover.Support
open Finset CQC.Hidden
variable {ι : Type*} [Fintype ι] {x z y : ℝ}

theorem on_circle (Q : ClosedLaw ι x z y) (h : 1 ≤ x^2+z^2) :
    ∀ i, Q.p i = 0 ∨ (Q.u i = x ∧ Q.v i = z) := by
  let d (i : ι) := (Q.u i-x)^2 + (Q.v i-z)^2
  have hd (i : ι) : 0 ≤ d i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hl (i : ι) : Q.p i * d i ≤ Q.p i*(1+x^2+z^2) -
      2*x*(Q.p i*Q.u i) - 2*z*(Q.p i*Q.v i) := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (Q.ball i) (Q.pos i),
      mul_nonneg (Q.pos i) (sq_nonneg (Q.w i))]
  have hn (i : ι) (_ : i ∈ univ) : 0 ≤ Q.p i * d i := mul_nonneg (Q.pos i) (hd i)
  have ht : (∑ i, Q.p i * d i) = 0 := by
    refine le_antisymm ((sum_le_sum (fun i _ => hl i)).trans ?_) (sum_nonneg hn)
    rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,Q.mass,
      Q.first,Q.second]
    linarith only [h]
  intro i
  rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp ht i (mem_univ _)) with e|e
  · exact .inl e
  right
  unfold d at e
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [e,sq_nonneg (Q.v i-z)]) (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [e,sq_nonneg (Q.u i-x)]) (sq_nonneg _)))⟩

theorem constant_average (Q : ClosedLaw ι x z y) (h : 1 ≤ x^2+z^2)
    (f : ℝ → ℝ → ℝ) : ∑ i, Q.p i * f (Q.u i) (Q.v i) = f x z := by
  have aux : ∀ i, Q.p i * f (Q.u i) (Q.v i) = Q.p i * f x z := by
    intro i
    rcases on_circle Q h i with e|⟨e,d⟩
    · simp [e]
    rw [e,d]
  simp_rw [aux]
  rw [← sum_mul,Q.mass,one_mul]

end CQC.Cover.Support
