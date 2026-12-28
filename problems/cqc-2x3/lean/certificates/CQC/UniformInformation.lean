import CQC.ClosedSmall
import CQC.CoverProduct

/-! A single relative information bound on a whole rectangle.
Endpoints with a zero mean are permitted in the non-strict statement.
No division by the information of the input state is needed. -/
noncomputable section
namespace CQC.Cover.Relative
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 800000

/-- Monotonicity of the normalized rate, including zero. -/
theorem normalize_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  have hb := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hab]

/-- The loss is bounded below by a fixed multiple of the total information
on a closed range. All ranks and empty measurement outcomes are allowed. -/
theorem uniform {Q R : Setting} {M : Mat AB} {k a b : ℝ}
    (hs : State M) (hk : 0 ≤ k)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : a ≤ smallMean Q R M) (hz : largeMean Q R M ≤ b)
    (hv : k * reserve Q R M ≤ Real.log 2 * defect Q R M) :
    k * a^2 * (1-b^2) / (1 + k * a^2 * (1-b^2)) * quantum M ≤ defect Q R M := by
  have h0 : 0 ≤ largeMean Q R M := (mean_order Q R M).1.trans (mean_order Q R M).2
  have h1 : 0 ≤ 1-b^2 := sub_nonneg.mpr
    ((pow_le_pow_left₀ (h0.trans hz) hb 2).trans (by norm_num))
  have h2 : 1-b^2 ≤ 1-largeMean Q R M^2 :=
    sub_le_sub_left (pow_le_pow_left₀ h0 hz 2) 1
  have h3 : k*a^2*(1-b^2) ≤ regionalRate k Q R M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hx 2) hk)
      h2 h1 (mul_nonneg hk (sq_nonneg _))
  exact le_trans (mul_le_mul_of_nonneg_right (normalize_mono
    (mul_nonneg (mul_nonneg hk (sq_nonneg _)) h1) h3) (subadditivity hs).1)
      (regional_bound Q R hs hk hv)

/-- A strictly positive relative rate rules out equality at every
non-product state, including singular ones. -/
theorem product_of_rate {Q R : Setting} {M : Mat AB} {r : ℝ} (hs : State M)
    (hr : 0 < r) (h : r * quantum M ≤ defect Q R M) :
    defect Q R M = 0 ↔ M = productOfMarginals M := by
  refine ⟨fun he => ?_,fun he => product_zero hs he Q R⟩
  rw [he] at h
  have hq := nonpos_of_mul_nonpos_right h hr
  exact (subadditivity hs).2.mp (le_antisymm hq (subadditivity hs).1)

end CQC.Cover.Relative
#print axioms CQC.Cover.Relative.normalize_mono
#print axioms CQC.Cover.Relative.uniform
#print axioms CQC.Cover.Relative.product_of_rate
