import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite geometry and operator estimates for
"Approximation on a spatial slab for thermal Wilson fields".
The field domains, reflection measures, infinite region algebras and
convergence of thermal traces lie outside these finite lemmas.
-/
namespace AxialLifts
open scoped RealInnerProductSpace

/-- Supports of the two copies after the twist. The positive x gap
uses w + δ − t for the reflected coordinate, including the shift. -/
theorem twisted (x t δ w η h Δ : ℝ)
    (he : 0 < η) (h1 : δ+η ≤ x) (h2 : x ≤ δ+w-η)
    (ht : |t| ≤ η/16) (hl : η/2 ≤ h) (hh : h ≤ 3*η/4)
    (hw : 4*η ≤ w-Δ) :
    -h/2 < t ∧ t < h/2 ∧ h/2 < w+δ-x ∧ w+δ-x < w-h/2 ∧
    h/2 < x-δ ∧ x-δ < w-h/2 ∧ δ+t < w+δ-t ∧ 0 < 2*(w-h)-2*Δ := by
  rcases abs_le.mp ht with ⟨ha,hb⟩
  repeat' apply And.intro
  all_goals linarith

/-- On the common support, subtraction of two disjoint arcs changes
the spatial length by twice Δ. The volume normalization then factors. -/
theorem correction (X Δ v t p : ℝ) :
    -p*((X-2*Δ)*v*t) = -p*(X*v*t)+2*(-p*((X-Δ)-X)*v*t) := by
  ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Coincident and separated products give three columns in the real
part of the weighted Hilbert--Schmidt inner product. -/
theorem tie (a b z : E)
    (haa : ⟪a,z⟫ = ⟪a,a⟫) (hab : ⟪a,z⟫ = ⟪a,b⟫)
    (hbb : ⟪b,z⟫ = ⟪b,b⟫) (hba : ⟪b,z⟫ = ⟪b,a⟫)
    (hzz : ⟪z,z⟫ = ⟪b,a⟫) : a = b ∧ z = a := by
  have h := real_inner_comm b a
  have normeq (x : E) (hh : ‖x‖^2 = 0) : x = 0 := by
    exact norm_eq_zero.mp (by nlinarith)
  constructor
  · apply sub_eq_zero.mp
    apply normeq
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  · apply sub_eq_zero.mp
    apply normeq
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [real_inner_comm a z]

/-- The adjoint approximation on a transferred unitary image only
needs contractivity on that image, plus the forward scalar pairing. -/
theorem star (T : E → F) (S : F → E) (x : E) (y : F)
    (h : ⟪S y,x⟫ = ⟪y,T x⟫) (hS : ‖S y‖ ≤ ‖y‖)
    (hxy : ‖x‖ = ‖y‖) :
    ‖S y-x‖^2 ≤ 2*‖x‖^2 - 2*⟪y,T x⟫ := by
  rw [norm_sub_sq_real, h]
  nlinarith [norm_nonneg (S y)]

/-- Coefficient loss in estimating a product column annihilated
by all tests from the chosen basis. -/
theorem quotient_kernel (u v : E) (r d : ℝ)
    (h1 : ‖u‖ ≤ 1) (h2 : ‖u-v‖ ≤ (1+r)*d) (h3 : ⟪v,u⟫ ≤ r*d) :
    ‖u‖^2 ≤ (1+2*r)*d := by
  have h4 := (real_inner_le_norm (u-v) u).trans
    (mul_le_of_le_one_right (norm_nonneg (u-v)) h1)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h4
  linarith

#print axioms twisted
#print axioms correction
#print axioms tie
#print axioms star
#print axioms quotient_kernel
end AxialLifts
