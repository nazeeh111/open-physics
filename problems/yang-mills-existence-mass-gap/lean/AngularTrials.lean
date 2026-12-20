import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Simultaneous angular trials. Physical covariance, availability of common
polynomial approximants and completeness of the trial sections are external
analytic hypotheses in the application.
-/
noncomputable section
namespace AngularTrials
open Finset
open scoped InnerProductSpace

/-- A single rotation which preserves the inner product separates two weights. -/
theorem separate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (R : H → H) (a b : ℂ) (hx : R x = a • x) (hy : R y = b • y)
    (preserves : ⟪R x, R y⟫_ℂ = ⟪x,y⟫_ℂ) (ha : star a * a = 1) (hne : b ≠ a) :
    ⟪x,y⟫_ℂ = 0 := by
  have h : star a * b ≠ 1 := by
    intro he
    have hn : star a ≠ 0 := by
      intro hf
      rw [hf, zero_mul] at ha
      exact zero_ne_one ha
    exact hne (mul_left_cancel₀ hn (he.trans ha.symm))
  rw [hx, hy, inner_smul_left, inner_smul_right] at preserves
  change star a * (b * ⟪x,y⟫_ℂ) = ⟪x,y⟫_ℂ at preserves
  have hz : (star a * b - 1)*⟪x,y⟫_ℂ = 0 := by
    rw [sub_mul, one_mul, mul_assoc, preserves, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

/-- The vacuum point cannot be excluded by boost orthogonality.
This statement applies only to a disjoint spectral set. -/
theorem zero_boost {E p t : ℝ} (h : 0 < E) (hp : p = 0) (ht : t ≠ 0) :
    p + t*E ≠ 0 := by
  rw [hp, zero_add]
  exact mul_ne_zero ht h.ne'

/-- Angular blocks separated by more than twice the largest initial weight. -/
theorem disjoint_weights (a b i j L : ℤ) (hi : i ≤ L) (hj : -L ≤ j)
    (hab : 2*L < b-a) : a+i < b+j := by linarith

/-- Positive contributions on a finite cover, including points at which
some but not all components vanish. -/
theorem simultaneous {ι : Type*} [Fintype ι] (a b : ι → ℝ) (g : ℝ)
    (hn : ∀ j, b j ≤ g*a j) (hs : ∃ i, b i < g*a i) :
    (∑ j, b j) < g*(∑ j, a j) := by
  rw [Finset.mul_sum]
  obtain ⟨i,hi⟩ := hs
  exact Finset.sum_lt_sum (fun j _ => hn j) ⟨i, Finset.mem_univ _, hi⟩

theorem uniform_window {a b δ M₀ M₂ mass low middle high : ℝ}
    (h : δ ≤ low + middle + high)
    (l : low ≤ a*M₀) (m : middle ≤ b*mass) (r : high ≤ M₂/b)
    (hb : 0 < b) (small : a*M₀ + M₂/b < δ/2) : δ/(2*b) < mass := by
  rw [div_lt_iff₀ (by positivity : 0 < 2*b)]
  linarith

/-- Abstract step identifying the value from uniform strict trials. -/
theorem extremum {ι X : Type*} (r : ι → X → ℝ) (m : X → ℝ)
    (best : X) (W : ℝ) (lb : ∀ i x, m x ≤ r i x)
    (low : ∀ i, ∃ x, W ≤ r i x)
    (high : ∀ t, (∀ i, ∃ x, t ≤ r i x) → t ≤ W)
    (common : ∀ g, m best < g → ∃ i, ∀ x, r i x < g) :
    W = m best := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨i,hi⟩ := common W h
    obtain ⟨x,hx⟩ := low i
    exact (not_lt_of_ge hx) (hi x)
  · exact high _ (fun i => ⟨best, lb i best⟩)

#print axioms separate
#print axioms zero_boost
#print axioms disjoint_weights
#print axioms simultaneous
#print axioms uniform_window
#print axioms extremum
end AngularTrials
