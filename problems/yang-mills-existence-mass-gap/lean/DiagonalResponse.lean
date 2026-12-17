import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite algebraic comparisons from "Reflection positivity and thermal
response in four dimensions". The Gaussian law, analytic continuation,
differentiation, support and limiting statements are outside this file.
-/
namespace DiagonalResponse

/-- Splitting off the contact polynomial in a transverse orientation.
s is the squared four-momentum, u a squared transverse component. -/
theorem pole_split (s u A B : ℝ) :
    (A+B*(s-u))*(s-u) = s*(A+B*(s-2*u))+u*(B*u-A) := by
  ring

theorem quantized_residue (A B u k : ℝ) (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hgrid : B*u = A*k^2) (hk : u = 0 ∨ 1 ≤ k^2) :
    0 ≤ u*(B*u-A) := by
  rcases hk with h|h
  · rw [h,zero_mul]
  · apply mul_nonneg hu
    rw [hgrid]
    linarith only [mul_le_mul_of_nonneg_left h hA]

theorem axial_residue (A B u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u) :
    0 ≤ (A+B*u)*u := by
  positivity

theorem residue_sum (A B C D u : ℝ) :
    (A+B*u)*u + u*(D*u-C) = u*(A-C+(B+D)*u) := by
  ring

/-- A reflected pair of exponentials is positive in a two-point test. -/
theorem rank_two (x y a b c d r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ x^2*(r*a^2+s*c^2) + 2*x*y*(r*a*b+s*c*d) +
      y^2*(r*b^2+s*d^2) := by
  have h₁ := mul_nonneg hr (sq_nonneg (x*a+y*b))
  have h₂ := mul_nonneg hs (sq_nonneg (x*c+y*d))
  linarith only [h₁,h₂]

theorem mixed_difference (t L A B : ℝ) (ht : 0 < t) (hL : 0 < L) :
    A/t - L/t*(B/L) = (A-B)/t := by
  field_simp
  ring

theorem crossed_mean (p A B : ℝ) :
    -(p-A)+(p-B) = A-B := by
  ring

theorem sound_identity (t f d dd : ℝ) (ht : 0 < t) :
    t*(t*dd-(f/t-d)) = t^2*dd-(f-t*d) := by
  field_simp
  ring

theorem response_bound (t A B D : ℝ) (ht : 0 < t)
    (hb : 0 ≤ B) (hd : 0 ≤ D) :
    (A-B)/t ≤ (A+D)/t := by
  exact div_le_div_of_nonneg_right (by linarith only [hb,hd]) ht.le

theorem power_ratio (A L t k : ℝ) (hA : 0 < A)
    (ht : 0 < t) (hk : 0 < k) :
    ((A-L)/t)/(k*A/t) = (1-L/A)/k := by
  field_simp
  left
  ring

theorem slow_ratio (f g x b : ℝ) (hg : 0 < g)
    (hx : 0 < x) (hb : 0 < b)
    (hsmall : g ≤ x^2) (hterm : b*x ≤ f) :
    b/x ≤ f/g := by
  apply (div_le_div_iff₀ hx hg).mpr
  have h₁ := mul_le_mul_of_nonneg_left hsmall hb.le
  have h₂ := mul_le_mul_of_nonneg_right hterm hx.le
  linarith only [h₁,h₂]

#print axioms pole_split
#print axioms quantized_residue
#print axioms axial_residue
#print axioms residue_sum
#print axioms rank_two
#print axioms mixed_difference
#print axioms crossed_mean
#print axioms sound_identity
#print axioms response_bound
#print axioms power_ratio
#print axioms slow_ratio
end DiagonalResponse
