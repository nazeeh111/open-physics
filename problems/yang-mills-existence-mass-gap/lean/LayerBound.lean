import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite susceptibility bound controls every nonnegative decreasing
layer sequence. Convexity and reflection give the required monotonicity
from the endpoint to the midpoint. -/
namespace LayerBound
open scoped BigOperators

/-- The sum may extend past the interval on which monotonicity is known. -/
theorem prefix_bound (u : ℕ → ℝ) {n N : ℕ} (hn : n ≤ N) (M : ℝ)
    (nonneg : ∀ i ≤ N, 0 ≤ u i) (lower : ∀ i ≤ n, u n ≤ u i)
    (budget : ∑ i ∈ Finset.range (N + 1), u i ≤ M) :
    ((n + 1 : ℕ) : ℝ) * u n ≤ M := by
  calc
    _ = ∑ _i ∈ Finset.range (n + 1), u n := by simp
    _ ≤ ∑ i ∈ Finset.range (n + 1), u i :=
      Finset.sum_le_sum (fun i hi => lower i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ ≤ ∑ i ∈ Finset.range (N + 1), u i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
      intro i hi _
      exact nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ ≤ M := budget

/-- Convexity on indices 1 through N−1 and interior reflection force the
interior slopes to be nonpositive left of the midpoint. The first
step is supplied separately, as it is by Cauchy–Schwarz for layer covariance. -/
theorem step_before_midpoint (u : ℕ → ℝ) (N : ℕ)
    (first : u 1 ≤ u 0) (reflect : ∀ j, 0 < j → j < N → u (N - j) = u j)
    (convex : ∀ j, 0 < j → j + 2 < N → 2 * u (j + 1) ≤ u j + u (j + 2))
    (i : ℕ) (left : 2 * i < N) : u (i + 1) ≤ u i := by
  by_cases zero : i = 0
  · subst i
    exact first
  let slope (j : ℕ) := u (j + 1) - u j
  have mono (k : ℕ) (hik : i ≤ k) : k + 1 < N → slope i ≤ slope k := by
    induction k, hik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro hk
      have h := convex k (by omega) (by omega)
      apply (ih (by omega)).trans
      dsimp [slope]
      linarith
  have h := mono (N - (i + 1)) (by omega) (by omega)
  dsimp [slope] at h
  have mirrorIndex : N - (i + 1) + 1 = N - i := by omega
  rw [mirrorIndex, reflect i (by omega) (by omega), reflect (i + 1) (by omega) (by omega)] at h
  linarith

/-- The quantitative layer estimate with all structural hypotheses exposed.
The period can be odd or even. The budget counts each layer once. -/
theorem symmetric_convex_bound (u : ℕ → ℝ) {n N : ℕ} (period : 0 < N)
    (left : 2 * n ≤ N) (M : ℝ)
    (first : u 1 ≤ u 0) (reflect : ∀ j, 0 < j → j < N → u (N - j) = u j)
    (convex : ∀ j, 0 < j → j + 2 < N → 2 * u (j + 1) ≤ u j + u (j + 2))
    (nonneg : ∀ i < N, 0 ≤ u i)
    (budget : ∑ i ∈ Finset.range N, u i ≤ M) :
    ((n + 1 : ℕ) : ℝ) * u n ≤ M := by
  have hperiod : N - 1 + 1 = N := by omega
  apply prefix_bound u (by omega : n ≤ N - 1) M (fun i hi => nonneg i (by omega)) _
    (by simpa only [hperiod] using budget)
  intro i hi
  induction n, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (step_before_midpoint u N first reflect convex j (by omega)).trans (ih (by omega))

#print axioms prefix_bound
#print axioms step_before_midpoint
#print axioms symmetric_convex_bound
end LayerBound
