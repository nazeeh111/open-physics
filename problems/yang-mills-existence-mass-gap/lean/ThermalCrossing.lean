import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Selected steps in "Strong locality from thermal correlations in two
tilted directions". The proofs address consequences of a scalar weighted
square, one-dimensional Taylor cancellation and uniform boundary passage.
The analytic continuation, energy bounds, positive inverse construction and
the actual transfer input are mathematical hypotheses outside this file.
-/

noncomputable section
namespace ThermalCrossing
open Finset Filter
open scoped Topology

/-- A weighted squared norm vanishing on a finite set of matrix entries
forces each entry norm there to vanish. All weights are strictly positive. -/
theorem square_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ j ∈ s, 0 < w j)
    (h : (∑ j ∈ s, w j * x j ^ 2) ≤ 0) :
    ∀ j ∈ s, x j = 0 := by
  intro j hj
  have hs : w j * x j ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
    exact single_le_sum (f := fun i => w i * x i ^ 2)
        (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) hj
  by_contra hx
  exact (not_lt_of_ge (hs.trans h)) (mul_pos (hw j hj) (sq_pos_of_ne_zero hx))

/-- The derivative of a Taylor polynomial evaluated backwards to zero.
Apply to real and imaginary parts of the integrated thermal function. -/
theorem backward_taylor (G : ℕ → ℝ → ℝ) (x : ℝ)
    (h : ∀ j, HasDerivAt (G j) (G (j+1) x) x) (m : ℕ) :
    HasDerivAt (fun t => ∑ j ∈ range (m+1), (-t)^j / (j.factorial : ℝ) * G j t)
      ((-x)^m / (m.factorial : ℝ) * G (m+1) x) x := by
  induction m with
  | zero => simpa using h 0
  | succ m ih =>
    have hx := (((hasDerivAt_id' x).neg.pow (m+1)).div_const
      ((m+1).factorial : ℝ)).mul (h (m+1))
    have hs := ih.add hx
    simp only [sum_range_succ] at hs ⊢
    convert hs using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : ((m : ℝ)+1) ≠ 0 := by positivity
    have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- A common boundary error bound allows passage to the limit without a
uniform bound on the individual constants identifying the real-time product. -/
theorem uniform_boundary {ι X : Type*} [MetricSpace X]
    {l : Filter ι} (approx : ι → ℕ → X) (target : ℕ → X) (B : ι → X) (b : X)
    (inner : ∀ k, Tendsto (fun i => approx i k) l (𝓝 (target k)))
    (outer : Tendsto target atTop (𝓝 b))
    (err : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i, dist (B i) (approx i k) < ε) :
    Tendsto B l (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨k, hk, ht⟩ := ((err _ he).and (Metric.tendsto_nhds.mp outer _ he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (inner k) _ he] with i hi
  have ht₁ := dist_triangle (B i) (approx i k) (target k)
  have ht₂ := dist_triangle (B i) (target k) b
  linarith only [ht₁,ht₂,hi,hk i,ht]

#print axioms square_zero
#print axioms backward_taylor
#print axioms uniform_boundary

end ThermalCrossing
