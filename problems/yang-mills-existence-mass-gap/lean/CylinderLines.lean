import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite algebra for Gaussian observations on a stationary Wilson
cylinder. This file does not formalize the probability disintegration,
the growth limits, or a physical energy estimate.
-/

namespace CylinderLines

/-- Projection of the conditional mean onto the sum of the two
neighboring observations. -/
theorem residual (r d x : ℝ) (hr : 0 < r)
    (h : d+x+2*r/(1+r)=1) : d+x = (1-r)/(1+r) := by
  have h1 : 1+r ≠ 0 := by linarith
  field_simp at h ⊢
  linarith

/-- The Fourier comparison has the exact temporal constant. -/
theorem frequency (r t : ℝ) (hr : 0 < r) (hb : r < 1) (ht : t ≤ 1) :
    ((1-r^2)/(1+r^2-2*r*t))/((1-r)/(1+r))-1 =
       2*r*(1+t)/(1+r^2-2*r*t) := by
  have h1 : 1-r ≠ 0 := by linarith
  have h2 : 1+r ≠ 0 := by linarith
  have h3 : 0 < 1+r^2-2*r*t := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb),
      mul_nonneg (le_of_lt hr) (sub_nonneg.mpr ht)]
  field_simp
  ring

/-- Rearranging the variance on a lower quantile. -/
theorem quantile (s d b r j q : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hq : 0 < q) (h : (s-d)*j ≤ b*r*d*q) :
    j/(r*q)*((s-d)/d) ≤ b := by
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (mul_pos hr hq) hd)]
  nlinarith

/-- The information estimate removes one unit of the ordinary
Poincaré coefficient. -/
theorem fisher (l : ℝ) (hl : 0 < l) : l*(1-1/l) = l-1 := by
  field_simp


theorem signal (a b m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    m/2*(1/a+1/b)*(2*a*b/(a+b)^2) = m/(a+b) := by
  have hp : 0 < a+b := add_pos ha hb
  field_simp
  ring

/-- One-step precision of a real Gaussian autoregression. -/
theorem gaussian (r : ℝ) (hr : 0 < r) (hb : r < 1) :
    (1+r^2)/(1-r^2)+2*(r/(1-r^2))=(1+r)/(1-r) := by
  have h1 : 1-r ≠ 0 := by linarith
  have h2 : 0 < 1-r^2 := by nlinarith
  field_simp
  ring

theorem compressed (s d : ℝ) (hd : 0 < d) (hs : d < s) :
    (s^2/d-s)/(s-d)=s/d := by
  have h : 0 < s-d := sub_pos.mpr hs
  field_simp
  ring

theorem band (r h k : ℝ) (hr : 0 < r) (hh : 0 < h) (hk : 0 < k)
    (hb : r < 1) (test : 4*r/(1-r)^2 ≤ 4/(h^2*k)) :
    h^2*k ≤ (1-r)^2/r := by
  have p : 0 < (1-r)^2 := sq_pos_of_pos (sub_pos.mpr hb)
  have p' : 0 < h^2*k := mul_pos (sq_pos_of_pos hh) hk
  rw [div_le_div_iff₀ p p'] at test
  rw [le_div_iff₀ hr]
  nlinarith

#print axioms residual
#print axioms frequency
#print axioms quantile
#print axioms fisher
#print axioms signal
#print axioms gaussian
#print axioms compressed
#print axioms band

end CylinderLines
