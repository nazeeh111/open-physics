import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite inequalities in "Thermal populations and vacuum thresholds from
separated Wilson correlations". The analytic and infinite-volume estimates
enter separately in the manuscript.
-/
noncomputable section
namespace CalibratedRank

/-- Each diagonal entry is one nonnegative term of the reflected trace. -/
theorem keep_diagonal {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ι → ℝ)
    (nn : ∀ i j, 0 ≤ w i j) :
    ∑ i ∈ s, w i i ≤ ∑ i ∈ s, ∑ j ∈ s, w i j := by
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.single_le_sum (f := w i) (fun j _ => nn i j) hi

/-- In doubled step units the opposite cuts preserve the exact period
even if the two marked widths differ. -/
theorem opposite_cuts {N a b r l : ℝ} (h : 2*r+a+b=N) :
    2*r + (a+l) + (b-l) = N := by linarith

/-- The larger of two phase differences controls the isolated frequency. -/
theorem good_cut {d x y : ℝ} (h : d ≤ x+y) :
    d/2 ≤ x ∨ d/2 ≤ y := by
  by_cases hx : d/2 ≤ x
  · exact Or.inl hx
  · exact Or.inr (by linarith)

/-- Two half-translations differing in one label isolate its translation. -/
theorem isolate_label {x u v : ℝ} (h : u = x*v) :
    (u-1)-(v-1)=v*(x-1) := by
  rw [h]
  ring

/-- A higher raw moment controls the clipping error of the fixed
one after taking the upper limit. -/
theorem clip_cost {z m n x y : ℝ} (hm : 0 < m)
    (h : x ≤ n/m*y) (hcost : n*y < z*m) :
    x < z := by
  have hh : n/m*y < z := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hm).mpr hcost
  exact h.trans_lt hh

/-- The loss from splitting a failed population among a finite list
of energy tests. -/
theorem common_initial {ι : Type*} (tests : Finset ι) (miss : ι → ℝ)
    {κ ε a good : ℝ} (hk : 0 < κ)
    (fail : ∀ i ∈ tests, κ * miss i ≤ ε)
    (split : a ≤ good + ∑ i ∈ tests, miss i) :
    a - (tests.card : ℝ) * (ε / κ) ≤ good := by
  have h₁ : ∑ i ∈ tests, miss i ≤ ∑ _i ∈ tests, (ε / κ) := by
    apply Finset.sum_le_sum
    intro i hi
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    exact fail i hi
  rw [Finset.sum_const, nsmul_eq_mul] at h₁
  linarith

/-- A fixed positive density margin absorbs the losses in a finite list. -/
theorem positive_population {κ ε a good n : ℝ} (hk : 0 < κ)
    (small : n * (ε) < κ * a)
    (loss : a - n * (ε / κ) ≤ good) :
    0 < good := by
  have h : n * (ε / κ) < a := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hk).mpr
    linarith
  linarith

/-- A positive threshold follows when the initial population lies
strictly below half the energy of the invariant count. -/
theorem threshold {m δ g : ℝ} (low : 2*δ < g)
    (support : g/2 ≤ 2*m + δ) :
    0 < g/4 - δ/2 ∧ g/4 - δ/2 ≤ m := by
  constructor <;> linarith

#print axioms keep_diagonal
#print axioms opposite_cuts
#print axioms good_cut
#print axioms isolate_label
#print axioms clip_cost
#print axioms common_initial
#print axioms positive_population
#print axioms threshold
end CalibratedRank
