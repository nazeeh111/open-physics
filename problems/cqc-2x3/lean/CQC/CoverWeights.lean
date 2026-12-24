import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
A quadratic comparison can use any real rescaling of its first variable.
This file checks the cone of weights, the contraction estimate and the
two ways of distributing the skew-information term.
-/
noncomputable section
namespace CQC.Cover
open Finset

theorem two_moments (p q r m s : ℝ) :
    ((p + q*(m+s) + r*(m+s)^2) + (p + q*(m-s) + r*(m-s)^2))/2 =
      p + q*m + r*(m^2+s^2) := by ring

theorem quadratic_cone {p q r a b d : ℝ}
    (f : ∀ u : ℝ, 0 ≤ p + q*u + r*u^2)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : b^2 ≤ a*d) :
    0 ≤ a*p + b*q + d*r := by
  rcases ha.eq_or_lt with h|h
  · have hb : b = 0 := by nlinarith
    have hr : 0 ≤ r := by
      by_contra! hr
      let v := 1 - p/r
      have A : 0 ≤ p + r*v^2 := by linarith [f v, f (-v)]
      have B : (p + r*v^2)*r = (p-r/2)^2 + 3*r^2/4 := by
        dsimp [v]
        have h0 := hr.ne
        field_simp
        ring
      have hp : 0 < r^2 := sq_pos_of_ne_zero hr.ne
      have hnon := mul_nonpos_of_nonneg_of_nonpos A hr.le
      rw [B] at hnon
      exact (not_lt_of_ge hnon) (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
    rw [← h, hb]
    simpa using mul_nonneg hd hr
  · let m := b/a
    let v := Real.sqrt (a*d-b^2)/a
    have h0 := h.ne'
    have hb : m*a = b := by dsimp [m]; field_simp
    have hd' : (m^2+v^2)*a = d := by
      dsimp [m,v]
      rw [div_pow, div_pow, Real.sq_sqrt (sub_nonneg.mpr hdet)]
      field_simp
      ring
    have g : 0 ≤ p + q*m + r*(m^2+v^2) := by
      rw [← two_moments]
      exact div_nonneg (add_nonneg (f _) (f _)) (by norm_num)
    have t := mul_nonneg g h.le
    rw [add_mul, add_mul, mul_assoc q, mul_assoc r, hb, hd'] at t
    linarith

theorem bernstein_weights (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 ≤ (1-x)^2 ∧ 0 ≤ 2*x*(1-x) ∧ 0 ≤ x^2 ∧
    (1-x)^2 + 2*x*(1-x) + x^2 = 1 := by
  exact ⟨sq_nonneg _, mul_nonneg (by positivity) (sub_nonneg.mpr hy),
    sq_nonneg _, by ring⟩

theorem bilinear {a b d e x z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    0 ≤ a + x*(d-a) + z*(b-a) + x*z*(e-b-d+a) := by
  have h : 0 ≤ (1-x)*((1-z)*a + z*b) + x*((1-z)*d + z*e) := by
    have h1 := sub_nonneg.mpr hx'
    have h2 := sub_nonneg.mpr hz'
    positivity
  linarith

theorem three_scores {x u v w : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ u) (hu' : u ≤ 1)
    (hv : -1 ≤ v) (hv' : v ≤ 1) (hw : -1 ≤ w) (hw' : w ≤ 1) :
    ((u-x)^2+(v-x)^2+(w-x)^2)/3 ≤ 1+2*x/3+x^2 := by
  have b : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → (y-x)^2 ≤ (1+x)^2 := by
    intro y l h
    nlinarith [mul_nonneg (show 0 ≤ 1+y by linarith)
      (show 0 ≤ 1+2*x-y by linarith)]
  have a : (u-x)^2 ≤ (1-x)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ 1+u-2*x by linarith)]
  linarith [b v hv hv', b w hw hw']

theorem contraction_identity (x z α f γ u v : ℝ) :
    x*(α*u+f*v+γ*u*v) =
       γ*(x*(1+u))*(z+v) + (α-z*γ)*(x*(1+u)) +
       x*(f-γ)*(z+v) + x*(z*γ-α-z*f) := by ring

theorem weighted_square {h l : ℝ} (hl : 0 < l) (hle : l < h) (a b : ℝ) :
    (a+b)^2/h ≤ a^2/l+b^2/(h-l) := by
  have hh := hl.trans hle
  have ht := sub_pos.mpr hle
  have hpos : 0 < h*l*(h-l) := by positivity
  apply le_of_mul_le_mul_left _ hpos
  have he : h*l*(h-l)*(a^2/l+b^2/(h-l)) -
      h*l*(h-l)*((a+b)^2/h) = ((h-l)*a-l*b)^2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ sq_nonneg ((h-l)*a-l*b))

theorem skew_budget {x θ β t I h ξ z : ℝ}
    (hx : 0 < x) (ht : x^2*t ≤ 1+2*x/3+x^2)
    (hθ : 0 ≤ θ) (hI : 0 ≤ I)
    (budget : θ*(1+2*x/3+x^2) + 3/2*β*((1+x)*(1+z))^2 + x^2*ξ ≤ 2*h/3) :
    (θ*t+ξ)*I + (3*β*((1+x)*(1+z))^2/(2*x^2))*I ≤ 2*h/(3*x^2)*I := by
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hI
  have hpos : 0 < x^2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add, show x^2 * (3*β*((1+x)*(1+z))^2/(2*x^2)) =
    3*β*((1+x)*(1+z))^2/2 by field_simp; ring,
    show x^2 * (2*h/(3*x^2)) = 2*h/3 by field_simp; ring]
  linarith [mul_le_mul_of_nonneg_left ht hθ]

theorem ordered_cost (V I h x v d : ℝ) (hx : 0 < x) (hh : 0 < h)
    (q : ℝ) (hq : q = h^2*(V-2*I/3)+2*h*x^2*v+x^4*d) :
    (h*V-q/h)/x^2 = 2*h/(3*x^2)*I-2*v-x^2/h*d := by
  rw [hq]
  field_simp
  ring

theorem spent_skew (a g t : ℝ) :
    t*(a-g) = 3/2*t*(a-(a/3+2*g/3)) := by ring

theorem positive_gap {G p h a b : ℝ} (hh : 0 ≤ h)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bound : p*(a+b) ≤ 2*(1+h)*G) : 0 ≤ G := by
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg hp (add_nonneg ha hb)).trans bound) (by positivity)

end CQC.Cover
