import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Comparison of spectral ranks at changing time steps.

The function N records the number of eigenvalues below a physical energy.
The min--max implication in bounded_rank is the input from operator theory.
No bound on the initial rank is presumed for every choice of starting index.
-/
noncomputable section
namespace CutoffComparison
open Real Filter
open scoped Topology

theorem allowance {x y t T μ ε : ℝ} (tx : 0 < t) (h : t ≤ T)
    (hm : 0 ≤ μ) (hy : y ≤ μ) (hε : 0 ≤ ε)
    (hle : exp (T*μ) * (ε/t) ≤ y-x) :
    exp (-t*y) + ε ≤ exp (-t*x) := by
  have hs : ε ≤ exp (-T*μ) * (t*(y-x)) := by
    have hv := mul_le_mul_of_nonneg_left hle (show 0 ≤ exp (-T*μ) * t by positivity)
    have he : exp (-T*μ) * t * (exp (T*μ) * (ε/t)) = ε := by
      rw [neg_mul, exp_neg]
      field_simp
      ring
    rw [he, mul_assoc] at hv
    exact hv
  have hs' : ε ≤ exp (-t*y) * (t*(y-x)) := by
    have hxy : 0 ≤ y-x := le_trans (by positivity) hle
    refine hs.trans (mul_le_mul_of_nonneg_right (exp_monotone ?_) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hy tx.le, mul_le_mul_of_nonneg_right h hm]
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (t*(y-x))) (exp_pos (-t*y)).le
  rw [← exp_add, show -t*y+t*(y-x) = -t*x by ring] at hu
  linarith only [hu,hs']

/-- Work backwards from each target. S is the cumulative error in energy units,
scaled by the common exponential Lipschitz factor. -/
theorem backward (N : ℕ → ℝ → ℕ) (S : ℕ → ℝ) {μ : ℝ} (mono : Monotone S)
    (step : ∀ i x y, 0 < x → y < μ → S (i+1) - S i ≤ y-x → N (i+1) x ≤ N i y)
    {n l : ℕ} (hnl : n ≤ l) (c : ℝ) (hc : 0 < c) (h : c + S l - S n < μ) :
    N l c ≤ N n (c + S l - S n) := by
  induction l, hnl using Nat.le_induction generalizing c with
  | base => simp
  | succ i hi ih =>
    let b := c + S (i+1) - S i
    have hb : 0 < b := by dsimp [b]; linarith [mono (Nat.le_succ i)]
    have hbμ : b < μ := by dsimp [b]; linarith [mono hi]
    refine (step i c b hc hbμ (by dsimp [b]; linarith)).trans ?_
    have he : b + S i - S n = c + S (i+1) - S n := by dsimp [b]; ring
    rw [← he]
    exact ih b hb (he.symm ▸ h)

/-- A convergent total cost controls the rank, irrespective of the size of
the initial segment. A concrete finite bound on n(b) is needed only at n. -/
theorem bounded_rank (N : ℕ → ℝ → ℕ) (S : ℕ → ℝ) {μ c total : ℝ}
    (mono : Monotone S) (lim : Tendsto S atTop (𝓝 total))
    (step : ∀ i x y, 0 < x → y < μ → S (i+1) - S i ≤ y-x → N (i+1) x ≤ N i y)
    (nc : ∀ i, Monotone (N i)) (hc : 0 < c) (hcμ : c < μ) :
    ∃ n M : ℕ, ∀ l, n ≤ l → N l c ≤ M := by
  obtain ⟨n, hn⟩ := (lim.eventually
    (lt_mem_nhds (show total - (μ-c) < total by linarith))).exists
  refine ⟨n, N n μ, fun l hl => ?_⟩
  have hu : S l ≤ total := ge_of_tendsto lim
    (by filter_upwards [eventually_ge_atTop l] with i hi; exact mono hi)
  have hs : c + S l - S n < μ := by linarith
  exact (backward N S mono step hl c hc hs).trans (nc n hs.le)

theorem trace_step {W A B V S : ℝ} (hv : 0 ≤ V)
    (h : W ≤ exp V * A) (h' : B ≤ exp S * (W + 1)) :
    B ≤ exp (S + V) * (A + 1) := by
  rw [exp_add, mul_assoc]
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  nlinarith only [h, add_one_le_exp V, hv]

#print axioms allowance
#print axioms backward
#print axioms bounded_rank
#print axioms trace_step
end CutoffComparison
