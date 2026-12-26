import CQC.SmallQuadratic

/-! Pricing the squared displacement of the support plane. -/
noncomputable section
namespace CQC.Small

theorem price_eta {A x z m n C E : ℝ} (h : Estimates A x z m n C) (a b : ℝ)
    (he : A*a^2+1/20*b^2+C*min 0 (a*b) ≤ E) :
    0 ≤ E ∧ (m*a+n*b)^2 ≤ multiplier A x z * E := by
  have hmul := mul_le_mul_of_nonneg_left he (ranges h).1
  have ha : 0 ≤ A := by linarith only [h.base]
  have hC : C ≤ 1/10 := by linarith only [h.mixX,h.x1]
  rcases le_total 0 (a*b) with hab|hab
  · rw [min_eq_left hab,mul_zero,add_zero] at he hmul
    exact ⟨(by positivity : 0 ≤ A*a^2+1/20*b^2).trans he,
      (same_direction h a b).trans hmul⟩
  rw [min_eq_right hab] at he hmul
  refine ⟨?_,(opposite_direction h hab).trans hmul⟩
  linarith only [he,mul_le_mul_of_nonpos_right hC hab,sq_nonneg (a+b),
    mul_le_mul_of_nonneg_right h.base (sq_nonneg a),sq_nonneg a]

theorem product_support {M B E eta g : ℝ} (he : E = B-M-eta) (he0 : 0 ≤ E)
    (hp : eta^2 ≤ g*E) (hg : g < M-eta) : M^2 ≤ B*(M-eta) := by
  have ht := hp.trans (mul_le_mul_of_nonneg_right hg.le he0)
  rw [he] at ht
  linarith only [ht]

theorem quadratic_support {M B eta : ℝ} (hb : 0 < B) (h : M^2 ≤ B*(M-eta))
    (y w : ℝ) : 2*M*y*w - (M-eta)*y^2 ≤ B*w^2 := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [sq_nonneg (B*w-M*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

end CQC.Small
