import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Algebraic parts of "A pressure bound from the forward cone and two
shifted trace constructions". This file does not implement complex
analytic continuation, approximation by logarithms or reconstruction
of the heat traces.
-/

namespace ShiftedSpectra

/-- A square root u+i v of 1−(x+i y)^2 maps the upper half-plane
inside the tube in the simultaneous time and shift variables. -/
theorem tube (u v x y : ℝ) (hu : 0 < u)
    (hreal : u^2-v^2 = 1-x^2+y^2) (him : u*v = -x*y) :
    |y| < u := by
  have H : (u^2-y^2)*(u^2+x^2)=u^2 := by
    linear_combination (u^2)*hreal + (u*v-x*y)*him
  have H' : 0 < u^2 - y^2 := by
    by_contra! h
    have hp : 0 ≤ u^2+x^2 := by positivity
    have hn := mul_nonpos_of_nonpos_of_nonneg h hp
    rw [H] at hn
    exact (not_le_of_gt (sq_pos_of_pos hu)) hn
  nlinarith [sq_abs y, abs_nonneg y]

theorem time_margin (u v : ℝ) (hu : 0 ≤ u) :
    (1:ℝ)/30 ≤ 1/2 - (7/30)*(u+1/2)/((u+1/2)^2+v^2) := by
  have hp : 0 < (u+1/2)^2+v^2 := by positivity
  rw [le_sub_comm, div_le_iff₀ hp]
  nlinarith [sq_nonneg u, sq_nonneg v]

/-- The diagonal pressure ratio stays below one on the real slit. -/
theorem radius (h e r : ℝ) (h0 : 0 ≤ h) (e0 : 0 ≤ e)
    (bound : h+e ≤ 1) (r1 : r ≤ 1) :
    h^2 + 2*e*r*h + e^2 ≤ 1 := by
  nlinarith [mul_nonneg (mul_nonneg h0 e0) (sub_nonneg.mpr r1)]

theorem cusp_coeff (x t e b : ℝ)
    (ht : 1-t = b*x^2) :
    1-(t^2+4*x^2*e^2/(1+x^2)^2) =
      x^2*(b*(1+t)-4*e^2/(1+x^2)^2) := by
  linear_combination (1+t)*ht

/-- Final comparison after the 256 rational quadrature bounds.
The individual root enclosures are tested by the companion script. -/
theorem certificate :
    250 * ((-1157081092719007453748022 : ℤ)+1136224682868781891266965)
         < -(256 * 2^74) := by norm_num

/-- The scaled monomial Laplacian after using t d/dt. -/
theorem monomial (g j v s l : ℝ) :
    (g+2*j*(1-v))^2 - (g+2*j*(1-v))
      - 4*s*l*(1-l) - 4*j*v*(1-v) - 2*j*v + 4*j*(j+1)*v*(1-v)
     = g^2-g-4*s*l*(1-l)+4*j*(1-v)*g+2*j*(2*j*(1-v)-1) := by ring

theorem cutoff (t b q : ℝ) (ht : 0 < t)
    (hq : t^2/(t^2+b^2) ≤ q) :
    t^2*(1-q) ≤ b^2 := by
  have hp : 0 < t^2+b^2 := by positivity
  have h := (div_le_iff₀ hp).mp hq
  by_cases hq' : q ≤ 1
  · nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hq')]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)) (sq_nonneg b)

/-- Each Fourier coefficient may lose at most one in rounding.
An additional mass equal to the number of characters restores
nonnegativity of the real error. -/
theorem round_error (n r : ℝ) (h : |r| ≤ n) :
    0 ≤ n+r ∧ n+r ≤ 2*n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith

theorem grid_cone (k x y z : ℝ)
    (hx : x^2 ≤ k^2) (hy : y^2 ≤ k^2) (hz : z^2 ≤ k^2) :
    x^2+y^2+z^2 ≤ (2*k)^2 := by
  nlinarith [sq_nonneg k]

#print axioms tube
#print axioms time_margin
#print axioms radius
#print axioms cusp_coeff
#print axioms certificate
#print axioms monomial
#print axioms cutoff
#print axioms round_error
#print axioms grid_cone

end ShiftedSpectra
