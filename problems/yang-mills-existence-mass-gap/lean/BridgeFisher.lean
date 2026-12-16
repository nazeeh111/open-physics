import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite comparison steps in "Wilson transfer energies, Euclidean gradients
and thermal pressure". The analytic inputs to these implications are not
assertions about the existence of a continuum gauge field.
-/

namespace BridgeFisher

/-- Cancellation of the two phase terms in the derivative of W* B W.
Only the imaginary scalar k is required to commute with B. -/
theorem phaseCancellation {A : Type*} [Ring A] (v w b d k : A)
    (central : k*b = b*k) :
    (1-v*k)*b*w + v*(-d)*w + v*b*(1+k*w) = b*w + v*b - v*d*w := by
  have h : v*(k*b)*w = v*(b*k)*w := by rw [central]
  calc
    _ = b*w + v*b - v*d*w - v*(k*b)*w + v*(b*k)*w := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Contribution of one oriented edge to the vertex action estimate. -/
theorem incidence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have n : 0 ≤ ‖x+y‖^2 := sq_nonneg _
  rw [norm_add_sq_real] at n
  rw [norm_sub_sq_real]
  linarith only [n]

/-- The Hilbert space comparison after the diagonal weight cancellation. -/
theorem variational (v r y p : ℝ)
    (h : (r+y)^2 ≤ 4*p*v) : r*y ≤ p*v := by
  nlinarith only [h, sq_nonneg (r-y)]

/-- The Fourier quotient decomposes into the two dispersion terms.
The variable x stands for the cosine of the temporal frequency. -/
theorem dispersion (l x : ℝ) :
    1-2*l*x+l^2 = (1-l)^2 + 2*l*(1-x) := by
  ring

/-- Averaged projection preserves the lower quadratic bound. -/
theorem projectedInformation (v f h d u : ℝ)
    (hv : 0 ≤ v) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hl : f ≤ h) (hu : u ≤ 2*h+4*d) (cs : (2*h)^2 ≤ v*u) :
    2*f^2 ≤ v*(f+2*d) := by
  have hh : 2*h^2 ≤ v*(h+2*d) := by
    nlinarith only [cs, mul_le_mul_of_nonneg_left hu hv]
  rcases le_total (2*f) v with h₁ | h₁
  · nlinarith only [mul_nonneg hv hd, mul_le_mul_of_nonneg_left h₁ hf]
  · have h₂ : 0 ≤ h-f := sub_nonneg.mpr hl
    nlinarith only [hh, mul_le_mul_of_nonneg_right h₁ h₂,
      mul_nonneg h₂ (hf.trans hl)]

/-- At coefficient one the logarithmic trace contracts by two thirds. -/
theorem critical (f d a : ℝ)
    (hf : 0 ≤ f) (hd : 0 ≤ d) (ha : a ≤ 1)
    (bound : f^2 ≤ a*d*(f+2*d)) : 3*f ≤ 2*(f+d) := by
  have hc : f^2 ≤ d*(f+2*d) := by
    have h : 0 ≤ f+2*d := by linarith only [hf, hd]
    nlinarith only [bound, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hd) h]
  by_contra he
  have hp : 0 < f-2*d := by linarith only [he]
  have hq : 0 < f+d := by linarith only [hp, hd]
  nlinarith only [hc, mul_pos hp hq]

theorem cubicMargin : (2:ℝ)/3 < ((7:ℝ)/8)^3 := by norm_num

#print axioms phaseCancellation
#print axioms incidence
#print axioms variational
#print axioms dispersion
#print axioms projectedInformation
#print axioms critical
#print axioms cubicMargin

end BridgeFisher
