import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Algebraic steps in "Growth of scalar spectral measures from a
short-distance comparison of stress correlations". The functional-analytic
and limiting estimates enter as hypotheses.
-/
noncomputable section
namespace ScalarGrowth

/-- Mass outside a fixed neighborhood costs a fixed positive amount
in the normalized integral. -/
theorem concentration_cost {a u : ℝ} (ha : 0 < a) (h : a ≤ u) :
    a / (1+a) ≤ u / (1+u) := by
  have hu : 0 < u := ha.trans_le h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- The derivative of the logarithmic cutoff pays for the same ratio. -/
theorem slope_factor {u t t₀ η : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t₀)
    (hle : t₀ ≤ t) (he : 0 ≤ η) :
    (5*η/2) * t₀^4 * (u/(1+u)) ≤ 5*η*t^4 * (u/(2+u)) := by
  have hv := pow_le_pow_left₀ ht hle 4
  have hr : u/(1+u)/2 ≤ u/(2+u) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [sq_nonneg u]
  calc
    _ = 5*η*t₀^4*(u/(1+u)/2) := by ring
    _ ≤ 5*η*t₀^4*(u/(2+u)) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)

/-- Conservation fixes the second coefficient and excludes a vanishing
Hessian term in a nonzero three-point function. -/
theorem scalar_tensor {a b : ℝ} (h : a+b/2=0) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    b = -2*a ∧ a ≠ 0 := by
  have hb : b = -2*a := by linarith
  refine ⟨hb,?_⟩
  intro hz
  rcases nonzero with h₁|h₂
  · exact h₁ hz
  · apply h₂
    rw [hb,hz]
    ring

/-- With normalized radii x and y the difference of two spherical
means removes a common regular part and recovers the singular coefficient. -/
theorem sphere_coeff {x y k a b : ℝ} (h : x ≠ y) (hk : k ≠ 0) :
    k * ((a*x/k+b)-(a*y/k+b)) / (x-y) = a := by
  have hxy := sub_ne_zero.mpr h
  field_simp
  ring

/-- Two equal opposite-position coefficients and zero same-position
coefficients give the factor in (6.2), with p standing for π. -/
theorem monopoles {a b c d p : ℝ} (ha : a=0) (hb : b=0) (hd : d=c) (hp : p ≠ 0) :
    (a+b+c+d) / (4*p^2) / (16*p^2) = c / (32*p^4) := by
  rw [ha,hb,hd]
  field_simp
  ring

/-- Reflection positivity detects a common nonzero pairing on a single
opposite-position coefficient. -/
theorem cross_pos {g c d : ℝ} (hg : g ≠ 0) (hd : 0 ≤ d) (h : g^2 ≤ c*d) :
    0 < c := by
  by_contra! hn
  have hle := mul_nonpos_of_nonpos_of_nonneg hn hd
  linarith [sq_pos_of_ne_zero hg]

/-- Square the two asymptotic estimates before comparing them. -/
theorem reflected_conflict {w s t a b c L : ℝ} (hc : 0 < c) (hl : 0 < L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (low : c ≤ L^4*w)
    (cs : w^2 ≤ s*t) (left : L^8*s ≤ a) (right : L^4*t ≤ b)
    (large : a*b < L^4*c^2) : False := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le low 2)
    (pow_nonneg hl.le 4)
  have h₂ := mul_le_mul_of_nonneg_left cs (pow_nonneg hl.le 12)
  have h₃ := mul_le_mul left right (by positivity) ((by positivity : 0 ≤ L^8*s).trans left)
  linarith only [large,h₁,h₂,h₃]

#print axioms concentration_cost
#print axioms slope_factor
#print axioms scalar_tensor
#print axioms sphere_coeff
#print axioms monopoles
#print axioms cross_pos
#print axioms reflected_conflict
end ScalarGrowth
