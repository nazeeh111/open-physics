import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic implications in "Gaussian lines and the spectrum of a Wilson
transfer matrix". No formalization of disintegration, stochastic
localization, the one-dimensional analytic domain, lattice estimates,
or the physical reconstruction is asserted.
-/

namespace RankOneTransfer

/-- One scalar update preserves the completed Gaussian mean up to its
fresh noise, and has the exact likelihood increment. -/
theorem update (x y s u g e : ℝ) :
    let z := e * u * x + g
    let y' := y + z*u
    let s' := s - e*u^2
    y' + s'*x = y + s*x + g*u ∧
      y'*x + s'*x^2/2 - (y*x + s*x^2/2) = z*(u*x)-e*(u*x)^2/2 := by
  dsimp
  constructor <;> ring

/-- The Gaussian tilt for one completed coordinate. -/
theorem complete (x y s z : ℝ) :
    (y+z)*x - z^2/(2*s) =
      y*x+s*x^2/2-(z-s*x)^2/(2*s) ∨ s = 0 := by
  by_cases h : s = 0
  · exact Or.inr h
  · left
    field_simp
    ring

/-- The component variance and Dirichlet lower bounds. -/
theorem component (r d n c : ℝ) (hc : 0 ≤ c)
    (h : r ≤ c*d) (hn : n = r+d) :
    r ≤ c/(1+c)*n ∧ n/(1+c) ≤ d := by
  have hp : 0 < 1+c := by linarith
  subst n
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith

theorem curvature (c q : ℝ) (hc : 0 ≤ c)
    (hq : q < 1/2) (h : c*(1-2*q) ≤ q) :
    c/(1+c) ≤ q/(1-q) := by
  have h1 : 0 < 1+c := by linarith
  have h2 : 0 < 1-q := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

theorem gaussian (q : ℝ) (hq : q < 1/2) :
    let c := q/(1-2*q)
    c/(1+c) = q/(1-q) := by
  dsimp
  have h1 : 1-2*q ≠ 0 := by linarith
  have he : 1+q/(1-2*q) = (1-q)/(1-2*q) := by
    field_simp
    ring
  rw [he, div_div_eq_mul_div]
  rw [div_mul_cancel₀ _ h1]

/-- Disagreement of two candidate signs implies separation loss. -/
theorem separation (n d x y : ℝ) (hd : n/4 ≤ d)
    (hx : x < n/8) (hy : y < n/8) (ht : d ≤ x+y) :
    False := by linarith

theorem sign_budget (j a : ℝ) (ha : 1 ≤ a) (hj : 64*a^2 ≤ j) :
    j*(j+2*a^2)/4 ≤ (3*j/4-2*a)^2 := by
  have ha2 : a ≤ a^2 := by nlinarith
  have hj0 : 0 ≤ j := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hj hj0, mul_le_mul_of_nonneg_left ha2 hj0]

theorem band (r d e : ℝ) (h : d ≤ 1-r) (h' : 1-e ≤ d) :
    r ≤ e := by linarith

#print axioms update
#print axioms complete
#print axioms component
#print axioms curvature
#print axioms gaussian
#print axioms separation
#print axioms sign_budget
#print axioms band

end RankOneTransfer
