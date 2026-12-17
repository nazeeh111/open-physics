import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic comparisons from "Null translations of the energy density
and a Euclidean criterion for a vacuum gap". The local charge estimate,
spectral decomposition, sampling limits, and phase comparisons remain
analytic arguments in the paper.
-/
noncomputable section
namespace NullPrimitive

/-- Low-mass portion of the regularized charge kernel. -/
theorem soft_low {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (h : s ≤ b^2) :
    1/(s*b^4) ≤ 2/(s^2*(s+b^2)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ s^2 by positivity)
  have H₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ s*b^2 by positivity)
  linarith

/-- Remaining timelike portion of the regularized charge kernel. -/
theorem soft_high {s b : ℝ} (hs : 0 < s) (h : b^2 ≤ s) :
    1/s^3 ≤ 2/(s^2*(s+b^2)) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ s^2 by positivity)
  linarith

/-- The lower angular endpoint is the mass square divided by E+k. -/
theorem null_endpoint {E k : ℝ} (h : 0 < E+k) :
    E-k=(E^2-k^2)/(E+k) := by
  apply (eq_div_iff h.ne').mpr
  ring

/-- The mass estimate on a nonvacuum gapped sector. -/
theorem gapped {m E p : ℝ} (hE : 0 < E)
    (hs : m^2 ≤ E^2-p^2) :
    m^2/(2*E) ≤ E-p := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [sq_nonneg (E-p)]

/-- The squared trial multiplier dominates the weighted squared
norm after multiplying by the null generator. -/
theorem trial {r x : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hx : 0 < x) :
    (x*((1-r)/x)^2)^2 ≤ ((1-r)/x)^2 := by
  have H : (1-r)^2 ≤ 1 := by nlinarith
  calc
    _ = (1-r)^2 * ((1-r)/x)^2 := by field_simp; ring
    _ ≤ 1 * ((1-r)/x)^2 := mul_le_mul_of_nonneg_right H (sq_nonneg _)
    _ = _ := by ring

/-- The backward heat increment dominates the spatial sine error. -/
theorem discrete_majorant {E p d a b : ℝ} (hd : 0 ≤ d)
    (hc : p^2 ≤ E^2) (ht : E+d*E^2/2 ≤ a)
    (hs : b-p ≤ d*p^2/2) : E-p ≤ a-b := by
  linarith [mul_le_mul_of_nonneg_left hc hd]

/-- Correct signs of the two null coordinates in the circular multiplier. -/
theorem circle (E p z w : ℂ) :
    -(E-p)*(z+Complex.I*w)/2-(E+p)*(z-Complex.I*w)/2 =
      -E*z+Complex.I*p*w := by ring

/-- Maxwell marginal after the null-coordinate Jacobian. -/
theorem maxwell (x y : ℝ) :
    (((x+y)/2)^6-((y-x)/2)^6)/2 =
      3/32*(x*y^5+(10/3)*x^3*y^3+x^5*y) := by ring

/-- The partial fractions of the squared Laguerre functional. -/
theorem laguerre {j : ℝ} (hj : 0 ≤ j) :
    (j+1)/((j+2)*(j+3))=2/(j+3)-1/(j+2) := by
  have h₂ : 0 < j+2 := by positivity
  have h₃ : 0 < j+3 := by positivity
  field_simp
  ring

/-- Passing from the penalty to a relative quadratic-form error. -/
theorem penalty {u B δ q : ℝ} (hB : 0 < B) (hh : 0 ≤ δ)
    (hq : (u/B)^2 ≤ q) : δ*u^2 ≤ δ*B^2*q := by
  calc
    _ = δ*B^2*(u/B)^2 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

/-- Quadratic perturbation leaves the denominator strictly positive. -/
theorem robust {q y c : ℝ} (hq : 0 < q) (hc : c < 1)
    (h : |q-y| ≤ c*q) : 0 < y := by
  have h₁ := (abs_le.mp h).2
  linarith [mul_lt_mul_of_pos_right hc hq]

/-- Three fixed circles cancel the first two radial errors. -/
theorem three_radii (r a b c : ℝ) :
    3/2*(a+b*(r/3)^2+c*(r/3)^4) -
    3/5*(a+b*(2*r/3)^2+c*(2*r/3)^4) +
    1/10*(a+b*r^2+c*r^4) = a := by ring

/-- Identity used to separate the two subtracted moments, with
    the tail in the zeroth and the signed interval in the first. -/
theorem end_terms (j a b u v s t r : ℝ) :
    (s*u - j*t*v + r) - (s*a - j*t*b) =
      r - s*(a-u) - j*t*(v-b) := by ring

/-- Control of the logarithmic term by a first-order power after
    two cancellations. The logarithmic bound is an input. -/
theorem radial_bound (x l b : ℝ) (hx : 0 ≤ x) (hl : l ≤ b) :
    x*(1+l) ≤ x*(1+b) := by
  exact mul_le_mul_of_nonneg_left (by linarith) hx

theorem divided_factors (u v : ℂ) (hu : u ≠ 0) :
    (1-(1-1/u)*v)*u = u-(u-1)*v := by
  field_simp

/-- A uniform lower bound on the difference on the test strip
    remains after shifting the two parameter integrals. -/
theorem shifted_integrals (a b F G e : ℝ) (hb : 0 ≤ b) (h : G-F ≤ e) :
    (a-b)*F-b*e ≤ a*F-b*G := by
  linarith [mul_le_mul_of_nonneg_left h hb]

/-- Both independent lower bounds are needed to bound the cost. -/
theorem dual_cost (k n B M : ℝ) (hm : 0 < M)
    (hn : k ≤ M*n) (hb : k ≤ M*B) : k/M ≤ min n B := by
  apply le_min
  · rw [div_le_iff₀ hm, mul_comm n M]
    exact hn
  · rw [div_le_iff₀ hm, mul_comm B M]
    exact hb

#print axioms soft_low
#print axioms soft_high
#print axioms null_endpoint
#print axioms gapped
#print axioms trial
#print axioms discrete_majorant
#print axioms circle
#print axioms maxwell
#print axioms laguerre
#print axioms penalty
#print axioms robust
#print axioms three_radii
#print axioms end_terms
#print axioms radial_bound
#print axioms divided_factors
#print axioms shifted_integrals
#print axioms dual_cost

end NullPrimitive
