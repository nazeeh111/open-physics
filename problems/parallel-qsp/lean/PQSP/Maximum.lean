import PQSP.Circle

/-! The reverse polynomial on the closed unit disk. -/
noncomputable section
namespace PQSP
open Finset Complex Metric
open scoped ComplexConjugate

variable {ι : Type*} {w z : ι → ℂ}

def reverseProduct (w : ι → ℂ) (s : Finset ι) (u : ℂ) : ℂ :=
  ∏ i ∈ s, (1-u*w i)*(1-u*conj (w i))

theorem analytic_product (w : ι → ℂ) (s : Finset ι) :
    Differentiable ℂ (reverseProduct w s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : reverseProduct w ∅ = fun _ => 1 := by funext; simp [reverseProduct]
    rw [he]
    exact differentiable_const _
  | @insert a s h ih =>
    have he : reverseProduct w (insert a s) =
        fun u => ((1-u*w a)*(1-u*conj (w a)))*reverseProduct w s u := by
      funext; simp [reverseProduct, h]
    rw [he]
    apply Differentiable.mul _ ih
    exact ((differentiable_const (1:ℂ)).sub (differentiable_id.mul_const _)).mul
      ((differentiable_const (1:ℂ)).sub (differentiable_id.mul_const _))

theorem reverse_norm (w : ι → ℂ) (s : Finset ι) {u : ℂ} (hu : u ≠ 0) :
    ‖reverseProduct w s u‖ = (‖u‖^2)^s.card * energy w s u⁻¹ := by
  unfold reverseProduct energy
  rw [norm_prod, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have e (v : ℂ) : 1-u*v = u*(u⁻¹-v) := by rw [mul_sub, mul_inv_cancel₀ hu]
  have c : ‖u⁻¹-conj (w i)‖ = ‖conj (u⁻¹)-w i‖ := by
    simpa using (norm_conj (u⁻¹-conj (w i))).symm
  unfold factor
  rw [e, e, norm_mul, norm_mul, norm_mul, c]
  ring

theorem growth {B : ℝ} {s : Finset ι} (hw : ∀ i, Lift (z i) (w i))
    (h : ∀ x : ℝ, |x| ≤ 1 → values z s x ≤ B) {t : ℂ} (ht : 1 ≤ ‖t‖) :
    energy w s t ≤ (‖t‖^2)^s.card * (weight w s * B) := by
  have hmax : ‖reverseProduct w s t⁻¹‖ ≤ weight w s * B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall (x := (0:ℂ)) (r := 1))
      (analytic_product w s).diffContOnCl ?_ (subset_closure ?_)
    · intro y hy
      have e : ‖y‖ = 1 := by
        rw [frontier_closedBall _ (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] at hy
        exact hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [e]; norm_num)
      have hy1 : ‖y⁻¹‖ = 1 := by rw [norm_inv, e, inv_one]
      rw [reverse_norm _ _ hy0, e, one_pow, one_pow, one_mul, boundary hw s hy1]
      exact mul_le_mul_of_nonneg_left (h _ ((abs_re_le_norm _).trans hy1.le))
        (weight_pos hw s).le
    · rw [mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ ht
  have h0 : 0 < ‖t‖ := by linarith
  rw [reverse_norm _ _ (inv_ne_zero (norm_pos_iff.mp h0)), norm_inv,
    inv_inv, inv_pow, inv_pow, inv_mul_le_iff₀ (by positivity)] at hmax
  exact hmax

end PQSP
