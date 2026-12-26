import Q733.Physical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two-coordinate contradiction at the exceptional ten-point support.
The hypotheses use the entries after the change of gauge and probabilities
in the original unitary coordinates, respectively. -/
namespace Q733.SparseRatio
noncomputable section
set_option maxHeartbeats 800000

theorem eliminate (a x₁ x₂ x₅ x₈ x₉ x₁₀ x₁₁ : ℂ)
    (h₁ : x₁+x₁₀=0) (h₂ : x₂+x₁₀=0) (h₃ : x₂+x₉=0)
    (h₄ : x₈+x₉+x₁₀=0) (h₅ : a*x₅+x₈=0)
    (h₆ : a*x₁₁+x₈=0) (h₇ : x₁+x₅+x₁₁=0) :
    (a-4)*x₁=0 := by
  linear_combination -4*h₁ + 2*h₂ - 2*h₃ + 2*h₄ - h₅ - h₆ + a*h₇

theorem filter_ratio (a x y z u v : ℂ)
    (h : a*(y*z*u) = v*x^2) :
    Complex.normSq a * (Complex.normSq y * Complex.normSq z * Complex.normSq u) =
      Complex.normSq v * Complex.normSq x ^ 2 := by
  simpa only [map_mul, map_pow] using congrArg Complex.normSq h

theorem probability (p q r s t : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h₁ : p ≤ r) (h₂ : p ≤ s) (h₃ : t ≤ 2*q) :
    t*p^2 < 16*(q*r*s) := by
  have h : p^2 ≤ r*s := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ hp hr.le
  have h' : 0 < q*r*s := mul_pos (mul_pos hq hr) hs
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg p),
    mul_le_mul_of_nonneg_left h hq.le, h']

theorem obstruction (a u : ℂ) (p q r s t : ℝ)
    (h : (a-4)*u=0) (hu : u ≠ 0)
    (h₀ : Complex.normSq a * (q*r*s) = t*p^2)
    (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h₁ : p ≤ r) (h₂ : p ≤ s) (h₃ : t ≤ 2*q) : False := by
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu)
  rw [e] at h₀
  have k : Complex.normSq 4 = 16 := by norm_num [Complex.normSq_apply]
  rw [k] at h₀
  exact (ne_of_lt (probability p q r s t hp hq hr hs h₁ h₂ h₃)) h₀.symm

theorem propagated_zero (z y : ℂ) (hz : z ≠ 0) (h : z*y=0) : y=0 :=
  (mul_eq_zero.mp h).resolve_left hz

theorem filtered_zero (d a y : ℂ) (hd : d ≠ 0) (ha : a ≠ 0)
    (h : a*(y/d)=0) : y=0 := by
  have g := propagated_zero a (y/d) ha h
  exact (div_eq_zero_iff.mp g).resolve_right hd

theorem binary_row (a b x y : ℂ) (h : a*x+b*y=0) (hb : b≠0) (hx : x=0) :
    y=0 := by
  apply propagated_zero b y hb
  simpa only [hx, mul_zero, zero_add] using h

theorem rank_one_scalar (x y t : ℂ)
    (h₁ : star x*x=t) (h₂ : star y*y=t) (h₃ : star x*y=0) :
    x=0 ∧ y=0 := by
  have e : t=0 := by
    rcases mul_eq_zero.mp h₃ with g|g
    · rw [g, zero_mul] at h₁
      exact h₁.symm
    · rw [g, mul_zero] at h₂
      exact h₂.symm
  rw [e] at h₁ h₂
  constructor
  · simpa using mul_eq_zero.mp h₁
  · simpa using mul_eq_zero.mp h₂

end
end Q733.SparseRatio
