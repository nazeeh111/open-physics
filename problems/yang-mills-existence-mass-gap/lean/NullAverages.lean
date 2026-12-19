import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite geometry, coefficients and boundary inequalities from "Compact
null averages of the energy density and their least vacuum variance".
No analytic, spectral or infinite-volume theorem is assumed in this file.
-/

namespace NullAverages

theorem null_coordinates (E p : ℝ) (x y : ℝ) (hx : x = E-p) (hy : y = E+p) :
    x*y = E^2-p^2 ∧ E = (x+y)/2 ∧ p = (y-x)/2 := by
  rw [hx, hy]
  constructor
  · ring
  constructor <;> ring

theorem rotated (U V : ℝ) :
    (U+V)^2/2 - (U-V)^2/2 = 2*U*V := by ring

theorem slit_inclusion (a r q h s T M : ℝ) (hT : 0 < T)
    (ha : a^2*s = 2*T*M^2*(1+h^2)) (hr : r^2 = a^2*(1+q^2)) :
    2*T*M^2*(1+h^2+q^2) ≤ r^2*s := by
  calc
    _ ≤ 2*T*M^2*(1+h^2+q^2) + 2*T*M^2*h^2*q^2 := by
      exact le_add_of_nonneg_right (by positivity)
    _ = (2*T*M^2*(1+h^2))*(1+q^2) := by ring
    _ = r^2*s := by rw [← ha, hr]; ring

theorem slit_barrier (a b s c : ℝ) (h : a^2-b^2=1) :
    (c*a)^2-(c*b)^2 = c^2 ∧ (a*s)^2-(b*s)^2 = s^2 := by
  constructor
  · calc
      _ = c^2*(a^2-b^2) := by ring
      _ = c^2 := by rw [h]; ring
  · calc
      _ = s^2*(a^2-b^2) := by ring
      _ = s^2 := by rw [h]; ring

theorem envelope_shift (R q : ℝ) :
    R^2*(1+q^2)-R^2=(R*q)^2 := by ring

theorem admissible_rectangle (x : ℝ) (hx : 0 < x) (ht : x < 3/4) :
    (1-2*x)^2+x < 1 := by
  linarith only [mul_lt_mul_of_pos_right ht hx]

theorem normalization (R a t : ℝ) (ha : R*a=R-3) :
    R*(a-t)=R-3-R*t := by linarith

theorem edge_interval (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (1+δ)^2-1 ≤ 3*δ := by
  linarith only [mul_le_mul_of_nonneg_right h1 h0]

theorem upper_loss (u v R : ℝ) (h : 2*u ≤ v) :
    -2*R+u-v ≤ -2*R-v/2 := by linarith

theorem dyadic_sum (a b c d : ℝ) :
    a+(b-a)/2+(c-b)/4+(d-c)/8 = a/2+b/4+c/8+d/8 := by ring

theorem critical_tail (x d r c : ℝ)
    (h : x*d ≤ c) (h2 : 8*c ≤ r*d) (hd : 0 < d) :
    2*x-r/2 ≤ -r/4 := by
  apply le_of_mul_le_mul_right _ hd
  linarith

theorem lab_interval (x r a : ℝ) (hx : x ≤ 1)
    (hr : 1 ≤ r) (ha : a ≤ r) : (x+a)/2 ≤ r := by linarith

theorem lab_momentum (s E r : ℝ) (hr : 1 ≤ r) (hE : 2*r ≤ E)
    (hs : s ≤ r) : 3*r^2 ≤ E^2-s := by
  have h1 := mul_self_le_mul_self (by linarith : 0 ≤ 2*r) hE
  have h2 := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ r)
  linarith

theorem shell_reduction (x y : ℝ) :
    (((x+y)/2)^6-((y-x)/2)^6)/(3*16*120) =
    (x*y^5+10*x^3*y^3/3+x^5*y)/30720 := by ring

theorem orthogonal_remainder (c a b : ℝ) (h : a = b)
    (hpos : 0 ≤ c - 2*a + b) : b ≤ c := by linarith

theorem maxwell_constant :
    (384:ℝ)^2 / 8 / 6 / 256 / 120 = 1/10 := by norm_num

theorem mass_cost (x u m : ℝ) (hx : 0 < x) (h : m^2 ≤ x*u) :
    m^2/x ≤ u := by
  rw [div_le_iff₀ hx, mul_comm u]
  exact h

theorem quantitative (m T : ℝ) (hm : 0 ≤ m)
    (h : 1 ≤ m^2*T) : 0 < m := by
  by_contra! h0
  have : m = 0 := le_antisymm h0 hm
  rw [this] at h
  norm_num at h

#print axioms null_coordinates
#print axioms rotated
#print axioms slit_inclusion
#print axioms slit_barrier
#print axioms envelope_shift
#print axioms admissible_rectangle
#print axioms normalization
#print axioms edge_interval
#print axioms upper_loss
#print axioms dyadic_sum
#print axioms critical_tail
#print axioms lab_interval
#print axioms lab_momentum
#print axioms shell_reduction
#print axioms orthogonal_remainder
#print axioms maxwell_constant
#print axioms mass_cost
#print axioms quantitative

end NullAverages
