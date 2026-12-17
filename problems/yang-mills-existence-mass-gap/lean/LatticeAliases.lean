import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite ingredients of one-grid recovery and the anisotropic Gaussian
example. The limiting spectral measures, harmonic comparison and random
fields remain analytic arguments.
-/
namespace LatticeAliases

theorem opposite_gap (N j r s : ℤ) :
    let A := j-r-s
    let B := N-j-r-s
    (4*r + A + (B+2*(s-r)) = N) ∧ (4*s + A + (B+2*(r-s)) = N) ∧
    (B+2*(s-r)) + (B+2*(r-s)) = 2*B := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem nonnegative_gaps (N j r s : ℤ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : 3*(r+s) ≤ N-j) :
    0 ≤ N-j-r-s+2*(s-r) ∧ 0 ≤ N-j-r-s+2*(r-s) := by
  constructor <;> linarith

theorem truncation (j b J : ℕ) (h : 2*(b+J) < j)
    (h' : j ≤ 2*(b+J+1)) :
    1 ≤ j - ((b+J)+(b+J)) ∧ j ≤ 2*(b+J+1) ∧
    2*(b+J+1) ≤ j+1 := by omega

theorem time_weight (alpha d L ell J : ℝ)
    (ha : d*L ≤ alpha) (hl : J ≤ ell) :
    (d*ell-d*J)*L-alpha*ell ≤ -alpha*J := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]

theorem square_error (x y z : ℝ) (h : x ≤ y+z) (hx : 0 ≤ x) :
    x^2 ≤ 2*y^2+2*z^2 := by
  have h' := mul_self_le_mul_self hx h
  nlinarith [sq_nonneg (y-z)]

theorem taylor_trade (e b w : ℝ) (h : e = b*w) (hb : 0 < b) :
    e/b + w = 2*w := by
  rw [h, mul_div_cancel_left₀ _ hb.ne']
  ring

theorem angular_margin (a L E n : ℝ) (hn : 0 < n)
    (hm : E < n*(a*L-E)) :
    E < a*L*(n/(n+1)) := by
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < n+1)]
  nlinarith

theorem exponential_exclusion (w C : ℝ) (hC : 0 < C)
    (hw : 0 ≤ w) (bound : ∀ x : ℝ, 0 < x → x*w ≤ C) : w = 0 := by
  by_contra ne
  have hp : 0 < w := lt_of_le_of_ne hw (Ne.symm ne)
  have hh := bound (2*C/w) (by positivity)
  rw [div_mul_cancel₀ _ ne] at hh
  linarith

theorem dispersion (x a P : ℝ) :
    (x + (P^2+2*a))^2 - (x-P^2)^2 = 4*(P^2+a)*(x+a) := by ring

theorem anisotropic_square (x b s : ℝ) (hx : 0 ≤ x)
    (hs : 272*b^2 = s^2) :
    b^2*(x+72)^2/(x+4) = s^2 + b^2*(x-64)^2/(x+4) := by
  have hp : 0 < x+4 := by linarith
  rw [← hs]
  field_simp
  ring

theorem endpoint_slack (x : ℝ)
    (h : x ≤ (15/2)^2 ∨ (17/2)^2 ≤ x) :
    272*(x+4) < (999/1000)^2 * (x+72)^2 := by
  rcases h with lo | hi
  · nlinarith [sq_nonneg (x-(15/2)^2)]
  · nlinarith [sq_nonneg (x-(17/2)^2)]

theorem alias_window (p b s : ℝ) (hs : (999:ℝ)/1000 ≤ s)
    (hb : 272*b^2 = s^2) (he : b^2*(p^2+72)^2/(p^2+4) < 1) :
    (15/2)^2 < p^2 ∧ p^2 < (17/2)^2 := by
  have h₀ := (div_lt_iff₀ (by positivity : 0 < p^2+4)).mp he
  have h₁ : (999/1000)^2 ≤ 272*b^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (p^2+72))
  constructor
  · by_contra bad
    nlinarith [endpoint_slack (p^2) (Or.inl (le_of_not_gt bad))]
  · by_contra bad
    nlinarith [endpoint_slack (p^2) (Or.inr (le_of_not_gt bad))]

theorem folded_margin (s E q t : ℝ) (hs : (999:ℝ)/1000 ≤ s)
    (he : s^2 + t ≤ E^2) (hq : q^2 ≤ (1/2)^2) :
    (2:ℝ)/3 < E^2-(q^2+t) := by nlinarith

theorem covariance_pencil (x y a A b : ℝ) :
    (x+A)*(b^2*(x+A)+y) - (A-a)*y =
      (x+a)*y + b^2*(x+A)^2 := by ring

theorem two_residues (x u v A : ℝ) (lo : u ≤ A) (hi : A ≤ v) :
    0 ≤ A-u ∧ 0 ≤ v-A ∧
    (A-u)*(x+v) + (v-A)*(x+u) = (v-u)*(x+A) := by
  exact ⟨sub_nonneg.mpr lo, sub_nonneg.mpr hi, by ring⟩

#print axioms opposite_gap
#print axioms nonnegative_gaps
#print axioms truncation
#print axioms time_weight
#print axioms square_error
#print axioms taylor_trade
#print axioms angular_margin
#print axioms exponential_exclusion
#print axioms dispersion
#print axioms anisotropic_square
#print axioms endpoint_slack
#print axioms alias_window
#print axioms folded_margin
#print axioms covariance_pencil
#print axioms two_residues

end LatticeAliases
