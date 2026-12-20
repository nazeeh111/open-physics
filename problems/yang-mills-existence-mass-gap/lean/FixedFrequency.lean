import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Scalar steps of the fixed-frequency argument. The field theory
and the spacelike support hypotheses are outside this file. -/
noncomputable section
namespace FixedFrequency

theorem interior {s E d u : ℝ} (hs : 0 ≤ s) (hE : s ≤ E)
    (hd : 0 ≤ d) (hc : d ≤ s/2) (hu : u ≤ d^2) :
    3*s^2/4 ≤ E^2-u := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ s/2+d by positivity),
    mul_nonneg (sub_nonneg.mpr hE) (show 0 ≤ E+s by linarith)]

/-- Factor the inverse square measure out of the angular estimate. -/
theorem kernel {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    x/(x+b)^2 ≤ 1/(4*b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x-b)]

theorem annulus {x b r : ℝ} (hr : 0 < r) (h : r ≤ x) (hb : 0 ≤ b) :
    x/(x+b)^2 ≤ 1/r := by
  have hx := hr.trans_le h
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h), mul_nonneg hx.le hb]

theorem cancel_exponent (h η ε : ℝ) :
    (1-η)*(2-ε)+η*(h-ε)+(h-1-ε)-(1+η)*(h+ε)
      = 1-2*η-(3+η)*ε := by ring

theorem parameters (γ : ℝ) (hγ : 0 < γ) (lt : γ < 1) :
    ∃ η ε : ℝ, γ/2 < η ∧ η < 1/2 ∧ 0 < ε ∧ ε < 1 ∧
      0 < 1-2*η-(3+η)*ε := by
  refine ⟨(γ+1)/4, (1-γ)/8, ?_, ?_, ?_, ?_, ?_⟩
  all_goals nlinarith [sq_nonneg (1-γ)]

theorem rationalize {B t a R Z u : ℝ}
    (hb : 0 < B) (ht : 0 < t) (ha : 0 < a)
    (hr : 0 < R) (hz : 0 ≤ Z)
    (r : R^2 = t^2+B^2) (z : Z^2 = a^2+B^2*u) :
    (R*Z-t*a)/B^2 = a/(R+t) + R*u/(Z+a) := by
  have l : R - t = B^2/(R+t) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  have k : Z - a = B^2*u/(Z+a) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  rw [show R*Z-t*a = (R-t)*a+R*(Z-a) by ring,l,k]
  field_simp
  ring

/-- The smaller input with zero transverse momentum solves this equation. -/
theorem root {B t a R Z u e : ℝ}
    (hb : 0 < B) (r : R^2 = t^2+B^2) (z : Z^2 = a^2+B^2*u)
    (e0 : B^2*e+t*a = R*Z) :
    B^2*e^2+2*t*a*e-a^2-R^2*u = 0 := by
  have h0 : (B^2*e+t*a)^2 = R^2*Z^2 := by rw [e0,mul_pow]
  apply mul_left_cancel₀ (show B^2 ≠ 0 by positivity)
  rw [z] at h0
  nlinarith only [h0, show R^2*a^2 = (t^2+B^2)*a^2 by rw [r]]

theorem minimum {B t a R u E e : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hp : 0 ≤ E) (he : 0 ≤ e)
    (h : B^2*e^2+2*t*a*e-a^2-R^2*u = 0)
    (hc : 0 ≤ B^2*E^2+2*t*a*E-a^2-R^2*u) : e ≤ E := by
  by_contra! gt
  have : 0 < (e-E)*(B^2*(e+E)+2*t*a) :=
    mul_pos (sub_pos.mpr gt) (by positivity)
  nlinarith

theorem dot_lower {B s u v : ℝ}
    (hs : s^2 ≤ 1/2) (hu : u ≤ B^2*s^2) (hv : 0 ≤ v) :
    B^2/4 ≤ (v-u+B^2)/2 := by
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg B)]

/-- Uniform control on the thin joint cut. -/
theorem uniform {B a u t R Z s C : ℝ} (hb : 0 < B) (ht : 0 < t)
    (hr : 0 < R) (hz : 0 ≤ Z) (hu : u ≤ B^2*s^2)
    (hal : B^2/4 ≤ a) (hau : a ≤ C*s^2) :
    a/(R+t) + R*u/(Z+a) ≤ (C/t+4*R)*s^2 := by
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hal
  have h1 : a/(R+t) ≤ (C/t)*s^2 := by
    rw [div_mul_eq_mul_div]
    apply le_trans (b := a/t)
    · exact div_le_div_of_nonneg_left ha.le ht (by linarith)
    · exact div_le_div_of_nonneg_right hau ht.le
  have h2 : R*u/(Z+a) ≤ 4*R*s^2 := by
    rw [div_le_iff₀ (by positivity)]
    have q : u ≤ 4*s^2*(Z+a) := by
      nlinarith [mul_le_mul_of_nonneg_left (show B^2/4 ≤ Z+a by linarith) (sq_nonneg s)]
    nlinarith only [mul_le_mul_of_nonneg_left q hr.le]
  rw [add_mul]
  exact add_le_add h1 h2

theorem rate_conflict {f e b c : ℝ} (h : c*b ≤ f)
    (exclusion : f ≤ e) (small : e < c*b) : False :=
  (not_lt_of_ge (h.trans exclusion)) small

#print axioms interior
#print axioms kernel
#print axioms annulus
#print axioms cancel_exponent
#print axioms parameters
#print axioms rationalize
#print axioms root
#print axioms minimum
#print axioms dot_lower
#print axioms uniform
#print axioms rate_conflict

end FixedFrequency
