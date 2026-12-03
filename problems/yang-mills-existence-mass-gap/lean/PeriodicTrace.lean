import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Periodic correlations of a slab insertion and its reflected adjoint.
The nonnegative weights can include the squared modulus of each matrix
element of the full slab insertion and a common positive normalization. -/
namespace PeriodicTrace
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Finite double transfer spectral sum with a left gap a and right gap b. -/
def traceSum (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ) (a b : ℕ) : ℝ :=
  ∑ ij : I × J, w ij.1 ij.2 * left ij.1 ^ a * right ij.2 ^ b

/-- Shifting one unit of time from one side to the other is log-convex.
The pointwise geometric-mean identity holds even for a zero eigenvalue. -/
theorem adjacent (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ)
    (hl : ∀ i, 0 ≤ left i) (hr : ∀ j, 0 ≤ right j) (hw : ∀ i j, 0 ≤ w i j)
    (a b : ℕ) :
    traceSum left right w (a + 1) (b + 1) ^ 2 ≤
      traceSum left right w (a + 2) b * traceSum left right w a (b + 2) := by
  unfold traceSum
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun ij _ => mul_nonneg (mul_nonneg (hw _ _) (pow_nonneg (hl _) _)) (pow_nonneg (hr _) _)
  · exact fun ij _ => mul_nonneg (mul_nonneg (hw _ _) (pow_nonneg (hl _) _)) (pow_nonneg (hr _) _)
  · intro ij _
    simp only [pow_succ]
    ring

/-- At fixed total free time m, C(s) has gap lengths m−s and s. -/
def correlation (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ) (m s : ℕ) : ℝ :=
  traceSum left right w (m - s) s

theorem log_convex (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ)
    (hl : ∀ i, 0 ≤ left i) (hr : ∀ j, 0 ≤ right j) (hw : ∀ i j, 0 ≤ w i j)
    {m s : ℕ} (hs : 0 < s) (hm : s < m) :
    correlation left right w m s ^ 2 ≤
      correlation left right w m (s - 1) * correlation left right w m (s + 1) := by
  have h := adjacent left right w hl hr hw (m - (s + 1)) (s - 1)
  have a1 : m - (s + 1) + 1 = m - s := by omega
  have a2 : m - (s + 1) + 2 = m - (s - 1) := by omega
  have b1 : s - 1 + 1 = s := by omega
  have b2 : s - 1 + 2 = s + 1 := by omega
  simpa only [correlation, a1, a2, b1, b2] using h

/-- In a transfer eigenbasis the commutator with the ell-th transfer power
multiplies each matrix element by the difference of the two eigenvalue
powers. Its weighted trace is the second difference at lag ell. -/
theorem commutator_identity (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ)
    (a b ell : ℕ) :
    traceSum left right (fun i j => w i j * (left i ^ ell - right j ^ ell) ^ 2) a b =
      traceSum left right w (a + 2 * ell) b -
        2 * traceSum left right w (a + ell) (b + ell) +
        traceSum left right w a (b + 2 * ell) := by
  simp only [traceSum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [two_mul ell, pow_add]
  ring

/-- The second difference is nonnegative, with no restriction on the lag
or on the two exterior gap lengths. -/
theorem second_difference_nonneg (left : I → ℝ) (right : J → ℝ) (w : I → J → ℝ)
    (hl : ∀ i, 0 ≤ left i) (hr : ∀ j, 0 ≤ right j) (hw : ∀ i j, 0 ≤ w i j)
    (a b ell : ℕ) :
    0 ≤ traceSum left right w (a + 2 * ell) b -
        2 * traceSum left right w (a + ell) (b + ell) +
        traceSum left right w a (b + 2 * ell) := by
  rw [← commutator_identity]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg
    (mul_nonneg (mul_nonneg (hw _ _) (sq_nonneg _)) (pow_nonneg (hl _) _))
    (pow_nonneg (hr _) _))

#print axioms adjacent
#print axioms log_convex
#print axioms commutator_identity
#print axioms second_difference_nonneg
end PeriodicTrace
