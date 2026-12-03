import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A discrete comparison bound for growth before a reciprocal pole. -/
namespace EscapeTime

/-- One comparison step. The smaller positive denominator B−cA suffices
both to justify the nonlinear update and to propagate the envelope A/B. -/
theorem comparison_step {x A B c : ℝ} (hB : 0 < B) (hc : 0 ≤ c)
    (room : 0 < B - c * A) (bound : x ≤ A / B) :
    c * x < 1 ∧ x / (1 - c * x) ≤ A / (B - c * A) := by
  have small : c * x < 1 := calc
    _ ≤ c * (A / B) := mul_le_mul_of_nonneg_left bound hc
    _ = (c * A) / B := by ring
    _ < 1 := (div_lt_iff₀ hB).mpr (by linarith)
  refine ⟨small, (div_le_div_iff₀ (sub_pos.mpr small) room).mpr ?_⟩
  nlinarith [(le_div_iff₀ hB).mp bound]

/-- Only steps below the prospective escape time, and only updates with
a positive denominator, are required. -/
theorem iterate_bound (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s 0) (j : ℕ)
    (step : ∀ i < j, c * s i < 1 → s (i + 1) ≤ s i / (1 - c * s i))
    (budget : (j : ℝ) * c * s 0 < 1) :
    s j ≤ s 0 / (1 - (j : ℝ) * c * s 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at budget ⊢
    have room : 0 < 1 - (j : ℝ) * c * s 0 - c * s 0 := by linarith
    have pos : 0 < 1 - (j : ℝ) * c * s 0 := by linarith [mul_nonneg hc hs]
    have current := ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) (by linarith)
    obtain ⟨small, nextBound⟩ := comparison_step pos hc room current
    calc
      s (j + 1) ≤ s j / (1 - c * s j) := step j (Nat.lt_succ_self _) small
      _ ≤ _ := nextBound
      _ = _ := by ring

/-- A strictly positive initial value cannot double before accumulated
dimensionless time j*c*s(0) reaches one half. -/
theorem doubling_time (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : 0 < s 0) (j : ℕ)
    (step : ∀ i < j, c * s i < 1 → s (i + 1) ≤ s i / (1 - c * s i))
    (doubled : 2 * s 0 ≤ s j) : (1 / 2 : ℝ) ≤ (j : ℝ) * c * s 0 := by
  by_contra! early
  have h := iterate_bound s c hc hs.le j step (by linarith)
  have hp : 0 < 1 - (j : ℝ) * c * s 0 := by linarith
  have hh := (le_div_iff₀ hp).mp (doubled.trans h)
  nlinarith [mul_pos hs (sub_pos.mpr early)]

#print axioms comparison_step
#print axioms iterate_bound
#print axioms doubling_time
end EscapeTime
