import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite steps in "A remote Wilson slice under independent heat on the links".
No stochastic definition or continuum passage is encoded in these checks.
-/

namespace OrbitHeat

/-- Inserting a common edge translation at the endpoints of a product. -/
theorem gaugeProduct {G : Type*} [Group G] (a b c d u v w x : G) :
    (a*u*b⁻¹)*(b*v*c⁻¹)*(c*w*d⁻¹)*(d*x*a⁻¹) =
      a*(u*v*w*x)*a⁻¹ := by
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Averaging the two Gaussian transportation costs. -/
theorem twoCopies {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : ‖x-y‖^2 ≤ 2*(‖x-z‖^2+‖y-z‖^2) := by
  have h : ‖(x-z)-(y-z)‖^2 ≤ 2*(‖x-z‖^2+‖y-z‖^2) := by
    have n : 0 ≤ ‖(x-z)+(y-z)‖^2 := sq_nonneg _
    rw [norm_add_sq_real] at n
    rw [norm_sub_sq_real]
    linarith only [n]
  rw [sub_sub_sub_cancel_right] at h
  exact h

/-- A small relative-entropy budget after preserving the joint term. -/
theorem keepCorrelation (joint marginal lower ref upper err : ℝ)
    (h : lower ≤ upper-joint)
    (u : upper ≤ ref+err-marginal/2)
    (l : ref-err ≤ lower) :
    joint+marginal/2 ≤ 2*err := by
  linarith only [h,u,l]

/-- Scalar form of the twice integrated conditional variance test. -/
theorem varianceFloor (a b score var : ℝ)
    (hv : 0 ≤ var)
    (hs : score ≤ b) (hpair : a^2 ≤ var*score) :
    a^2 ≤ var*b := by
  exact hpair.trans (mul_le_mul_of_nonneg_left hs hv)

/-- Squared bound after projecting on the noisy raw slab. -/
theorem projectionLoss (h j d loss : ℝ)
    (h₀ : 0 ≤ h)
    (cs : 2*h^2 ≤ 2*h*j+loss*d) (hbig : j ≤ h) :
    4*h^2*(h-j)^2 ≤ loss^2*d^2 := by
  have h₁ : 0 ≤ 2*h*(h-j) := mul_nonneg
    (mul_nonneg (by norm_num) h₀) (sub_nonneg.mpr hbig)
  have h₂ : 2*h*(h-j) ≤ loss*d := by linarith only [cs]
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  exact (show 4*h^2*(h-j)^2 = (2*h*(h-j))^2 by ring).trans_le
    (h₃.trans_eq (by ring))

theorem omittedCells :
  (3:ℚ)*(1/2-7/8+1/64) = -69/64 := by norm_num

theorem terminalExponent :
  (3:ℚ)-1/2-1/2=2 := by norm_num

#print axioms gaugeProduct
#print axioms twoCopies
#print axioms keepCorrelation
#print axioms varianceFloor
#print axioms projectionLoss
#print axioms omittedCells
#print axioms terminalExponent
end OrbitHeat
