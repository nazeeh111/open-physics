import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
Selected finite steps in "The plaquette differential and twisted
determinants on Wilson lattices". The algebraic identities assume
operators with the indicated commutators. The analytic small-ball
estimate and the comparison of pressure are separate arguments.
-/

namespace BianchiWinding

/-- The two lists of adjacent path ratios sharing just their endpoints. -/
theorem cube {G : Type*} [Group G] (a b c d e f : G) :
    (a*b⁻¹)*(b*c⁻¹)*(c*d⁻¹) = (a*e⁻¹)*(e*f⁻¹)*(f*d⁻¹) := by
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Quaternion multiplication and Lie brackets give the square
identity of the principal-triple test. The symbols x,y,z stand for
the scaled summands I_i ⊗ ad(t_i), and u,v,w for ad(t_i)^2. -/
theorem principal {R : Type*} [Ring R] (x y z u v w : R)
    (h₁ : x*x = -u) (h₂ : y*y = -v) (h₃ : z*z = -w)
    (h₄ : x*y+y*x = z) (h₅ : y*z+z*y = x) (h₆ : z*x+x*z = y) :
    (x+y+z)^2 = x+y+z-(u+v+w) := by
  calc
    _ = x*x + y*y + z*z + (x*y+y*x) + (y*z+z*y) + (z*x+x*z) := by noncomm_ring
    _ = _ := by rw [h₁,h₂,h₃,h₄,h₅,h₆]; abel

open scoped RealInnerProductSpace

/-- Injectivity from the quadratic identity and zero common kernel. -/
theorem injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ[ℝ] H) (x y z : H → H)
    (hp : ∀ v, ⟪A (A v) - A v,v⟫ = ‖x v‖^2 + ‖y v‖^2 + ‖z v‖^2)
    (hc : ∀ v, x v = 0 → y v = 0 → z v = 0 → v = 0) :
    Function.Injective A := by
  have hz (v : H) (h : A v = 0) : v = 0 := by
    have he := hp v
    rw [h, map_zero, sub_zero, inner_zero_left] at he
    apply hc
    · apply norm_eq_zero.mp
      nlinarith only [he, sq_nonneg ‖y v‖, sq_nonneg ‖z v‖]
    · apply norm_eq_zero.mp
      nlinarith only [he, sq_nonneg ‖x v‖, sq_nonneg ‖z v‖]
    · apply norm_eq_zero.mp
      nlinarith only [he, sq_nonneg ‖x v‖, sq_nonneg ‖y v‖]
  intro a b hab
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, hab, sub_self]

/-- The good-edge criterion on every nonexceptional simple cycle. -/
theorem cycleCost (length cost winding N : ℝ)
    (ht : N * |winding| ≤ 2*length)
    (hw : winding ≠ 0 → length ≤ 2*cost) (hc : 0 ≤ cost) :
    N * |winding| ≤ 4*cost := by
  by_cases h : winding = 0
  · rw [h,abs_zero,mul_zero]; linarith only [hc]
  · linarith only [ht,hw h]

/-- Two shortest-path inequalities after the subtraction of the winding. -/
theorem seam (ω h k w : ℝ) (forward : k ≤ h + (w-ω))
    (back : h ≤ k + (w+ω)) :
    |ω+k-h| ≤ w := by
  rw [abs_le]
  constructor <;> linarith only [forward,back]

/-- Cancellation of the vertex potentials in a permutation of the
matrix labels. No assumption on the dimension of a site block is needed. -/
theorem degree {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (h ω : ι → ℝ)
    (c : ℝ) (weights : ∀ i, |ω i + h (σ i) - h i| ≤ c) :
    |∑ i, ω i| ≤ Fintype.card ι * c := by
  have hc : ∑ i, h (σ i) = ∑ i, h i := Equiv.sum_comp σ h
  have bound : |∑ i, (ω i + h (σ i) - h i)| ≤ Fintype.card ι * c := by
    calc
      _ ≤ ∑ i, |ω i + h (σ i) - h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, c := Finset.sum_le_sum (fun i _ => weights i)
      _ = _ := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, add_sub_cancel_right] at bound
  exact bound

#print axioms cube
#print axioms principal
#print axioms injective
#print axioms cycleCost
#print axioms seam
#print axioms degree
end BianchiWinding
