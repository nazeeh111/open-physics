import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real scalar bounds used after the analytic Fisher-information inequality. -/
namespace FisherBound

/-- The exact nonnegative root bound, including zero information. -/
theorem quadratic_root {t lam info : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    (hi : 0 ≤ info) (h : lam * t ^ 2 ≤ 2 * info * (1 - t)) :
    t ≤ (Real.sqrt (info ^ 2 + 2 * info * lam) - info) / lam := by
  have hn : 0 ≤ info ^ 2 + 2 * info * lam := by positivity
  have hs : (lam * t + info) ^ 2 ≤ info ^ 2 + 2 * info * lam := by
    nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr h)]
  have hroot : lam * t + info ≤ Real.sqrt (info ^ 2 + 2 * info * lam) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hn]
    exact hs
  apply (le_div_iff₀ hlam).mpr
  linarith [mul_comm lam t]

/-- A rational contraction deficit uniform at zero information. -/
theorem contraction {t lam info : ℝ} (hlam : 0 < lam) (hi : 0 ≤ info)
    (h : lam * t ^ 2 ≤ 2 * info * (1 - t)) :
    lam / (2 * (lam + info)) ≤ 1 - t := by
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg hlam.le (sq_nonneg (1 - t))]

/-- A lower Casimir bound and an upper information bound give a common
strict contraction for every admissible Fourier mode. -/
theorem uniform_contraction {t lam info gap cap : ℝ} (ht : t ≤ 1)
    (hgap : 0 < gap) (hlam : gap ≤ lam) (hi : 0 ≤ info) (hcap : info ≤ cap)
    (h : lam * t ^ 2 ≤ 2 * info * (1 - t)) :
    t ≤ 1 - gap / (2 * (gap + cap)) ∧ 1 - gap / (2 * (gap + cap)) < 1 := by
  have hc := hi.trans hcap
  have hb : gap * t ^ 2 ≤ 2 * cap * (1 - t) := calc
    gap * t ^ 2 ≤ lam * t ^ 2 := mul_le_mul_of_nonneg_right hlam (sq_nonneg t)
    _ ≤ 2 * info * (1 - t) := h
    _ ≤ 2 * cap * (1 - t) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht)
  constructor
  · linarith [contraction hgap hc hb]
  · have hp : 0 < gap / (2 * (gap + cap)) := by positivity
    linarith

#print axioms quadratic_root
#print axioms contraction
#print axioms uniform_contraction
end FisherBound
