import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic and order-of-limits steps in "A thermal trace criterion for a
spectral gap in a selected gauge theory". These statements do not establish
the physical assumptions or a decay estimate for the regulated pressures.
-/

noncomputable section
namespace ThermalSeparation
open Filter Finset

/-- Comparing a fixed left side with an upper error and a lower limit.
Apply first in the mesh variable and then in the period. -/
theorem fixed_comparison {ι : Type*} (f : Filter ι)
    (x y : ι → ℝ) (X Y L : ℝ)
    (hf : ∀ i, L ≤ x i + y i)
    (hx : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f, x i < X + ε)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in f, y i < Y + ε) :
    L ≤ X + Y := by
  by_contra! hn
  let d := (L - X - Y)/3
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨i,h1,h2⟩ := ((hy d hd).and_eventually (hx d hd)).exists
  unfold d at h1 h2
  linarith only [h1,h2,hf i,hn]

/-- For both previous lists, conditioning reduces each marginal chain sum. -/
theorem residual_budget {ι : Type*} (S : Finset ι) (a b z : ι → ℝ)
    (ca cb : ℝ) (ha : ∑ i ∈ S, a i ≤ ca)
    (hb : ∑ i ∈ S, b i ≤ cb) :
    ∑ i ∈ S, (a i + b i - z i) ≤ ca + cb - ∑ i ∈ S, z i := by
  rw [sum_sub_distrib, sum_add_distrib]
  linarith


/-- Accounting identity for the two prediction costs and the pair information. -/
theorem paired_identity {ι : Type*} (S : Finset ι)
    (ta tb a b z : ι → ℝ) (ha hb ca cb : ℝ) :
    (∑ i ∈ S, ((ta i - a i) + (tb i - b i) + (a i + b i - z i))) =
    ((∑ i ∈ S, ta i) - ha) + ((∑ i ∈ S, tb i) - hb)
       + (ha-ca) + (hb-cb) + (ca+cb-∑ i ∈ S, z i) := by
  simp only [sum_sub_distrib, sum_add_distrib]
  ring

/-- Taking the square of the conditional prediction after the tail error. -/
theorem prediction_sq (a v M h : ℝ) (ha : 0 ≤ a)
    (hb : a ≤ v + 3*M*h) :
    a^2 ≤ 2*v^2 + 18*M^2*h^2 := by
  have ht := pow_le_pow_left₀ ha hb 2
  nlinarith only [ht, sq_nonneg (v - 3*M*h)]

/-- A geometric comparison for the independent reference on a cycle.
The two adjacent gap bounds each occur once after multiplication. -/
theorem product_reference (a b c x y z : ℝ)
    (ha : a^2 ≤ x*y) (hb : b^2 ≤ y*z) (hc : c^2 ≤ z*x) :
    (a*b*c)^2 ≤ (x*y*z)^2 := by
  calc
    (a*b*c)^2 = a^2*b^2*c^2 := by ring
    _ ≤ (x*y)*(y*z)*(z*x) := by
        apply mul_le_mul _ hc (sq_nonneg _)
        · exact mul_nonneg ((sq_nonneg _).trans ha) ((sq_nonneg _).trans hb)
        · exact mul_le_mul ha hb (sq_nonneg _) ((sq_nonneg _).trans ha)
    _ = _ := by ring

#print axioms fixed_comparison
#print axioms residual_budget
#print axioms paired_identity
#print axioms prediction_sq
#print axioms product_reference

end ThermalSeparation
