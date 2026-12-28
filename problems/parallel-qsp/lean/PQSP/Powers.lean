import PQSP.Contacts

/-! Finite steps in the proofs for powers of an even Chebyshev polynomial.
The hypotheses isolate the analytic estimates used by the paper. -/

noncomputable section
namespace PQSP.Powers
open Finset

/-- One inverse Laplacian row after deleting its diagonal. The integer
is half the sum of two consecutive multiplicity differences. -/
theorem row {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (x B : ℝ) (n : ℤ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hrow : (n : ℝ) = ∑ i ∈ s, w i * (z i - x))
    (hgap : ∀ i ∈ s, |z i - x| ≤ 2*B)
    (hdiag : (∑ i ∈ s, w i) * B < 1) :
    n = -1 ∨ n = 0 ∨ n = 1 := by
  have bound : |(n : ℝ)| < 2 := by
    rw [hrow]
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    calc
      _ ≤ ∑ i ∈ s, w i * (2*B) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hgap i hi) (hw i hi)
      _ < 2 := by rw [← sum_mul]; linarith
  rw [abs_lt] at bound
  have a : (-2 : ℤ) < n := by exact_mod_cast bound.1
  have b : n < (2 : ℤ) := by exact_mod_cast bound.2
  omega

/-- Alternating second differences telescope because the root entries
occur in adjacent pairs. No periodicity is needed for this identity. -/
theorem telescope (s : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (-1:ℝ)^k * ((s k + s (k+1))/2)) =
      (s 0 - (-1:ℝ)^n * s n)/2 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ, h, pow_succ]
    ring

/-- A long model string has unit alternating second differences.
The error from a string with bounded end values is at least n-M. -/
theorem drift (s : ℕ → ℝ) (n : ℕ) (M : ℝ)
    (a : |s 0| ≤ M) (b : |s n| ≤ M) :
    (n : ℝ) - M ≤ ∑ k ∈ range n,
      |1 - (-1:ℝ)^k * ((s k + s (k+1))/2)| := by
  have endpts : |(-1:ℝ)^n * s n| ≤ M := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact b
  calc
    _ ≤ ∑ k ∈ range n, (1 - (-1:ℝ)^k * ((s k + s (k+1))/2)) := by
      rw [sum_sub_distrib, telescope, sum_const, card_range, nsmul_eq_mul]
      linarith [(abs_le.mp a).2, (abs_le.mp endpts).1]
    _ ≤ _ := sum_le_sum fun _ _ => le_abs_self _

/-- Two boundaries require opposite heights. If each site costs at
least g in one comparison, one of the total losses is at least Ng/2. -/
theorem boundaries {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (g : ℝ)
    (h : ∀ i ∈ s, g ≤ a i + b i) :
    s.card*g/2 ≤ max (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  have both : (∑ _ ∈ s, g) ≤ ∑ i ∈ s, (a i + b i) := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at both
  rcases le_total (∑ i ∈ s, a i) (∑ i ∈ s, b i) with h'|h'
  · rw [max_eq_right h']; linarith
  · rw [max_eq_left h']; linarith

/-- The two costs 1/M^2 and M^2/p give a lower bound of order
1/sqrt(p) for the excess eta. Constants are kept explicit. -/
theorem scale (M p a b eta : ℝ)
    (h1 : a ≤ eta * M^2) (h2 : b * M^2 ≤ p * eta)
    (he : 0 ≤ eta) (hb : 0 ≤ b) :
    a*b ≤ p * eta^2 := by
  calc
    _ ≤ (eta * M^2)*b := mul_le_mul_of_nonneg_right h1 hb
    _ = eta * (b * M^2) := by ring
    _ ≤ eta * (p*eta) := mul_le_mul_of_nonneg_left h2 he
    _ = _ := by ring

/-- Signed-word lower bound. For a word, d is its deficit under the
grid average, f its derivative test. Aligned words have f ≤ 0. -/
theorem signed {ι : Type*} (s : Finset ι) (w d f : ι → ℝ) (p c : ℝ)
    (hp : 0 ≤ p)
    (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1)
    (hf : ∀ i ∈ s, |f i| ≤ 3*p/2)
    (halign : ∀ i ∈ s, f i ≤ 0 ∨ 1/2 ≤ d i)
    (total : (∑ i ∈ s, w i) = 1)
    (avg : (∑ i ∈ s, w i * d i) = 0)
    (test : (∑ i ∈ s, w i * f i) = c) :
    4*c ≤ 9*p * ((∑ i ∈ s, |w i|) - 1) := by
  have h : (∑ i ∈ s, (4 * (w i * f i) - 12*p * (w i * d i) + 9*p * w i))
      ≤ ∑ i ∈ s, 9*p * |w i| := by
    refine sum_le_sum fun i hi => ?_
    have bound : |4 * f i - 12*p * d i + 9*p| ≤ 9*p := by
      rw [abs_le]
      constructor
      · nlinarith [(abs_le.mp (hf i hi)).1, (hd i hi).2]
      · rcases halign i hi with nonpos|defect
        · nlinarith [(hd i hi).1]
        · nlinarith [(abs_le.mp (hf i hi)).2]
    calc
      _ = (4 * f i - 12*p * d i + 9*p) * w i := by ring
      _ ≤ |(4 * f i - 12*p * d i + 9*p) * w i| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum, test, total, avg] at h
  linarith

/-- The exact value of the stated sufficient trial rule. This is
a ceiling calculation under two amplitude bounds. -/
theorem trials (p : ℕ) (A : ℝ) (hp : 23 ≤ p)
    (hl : 1 < A) (hu : A ≤ 1 + 50/(2:ℝ)^p) :
    ⌈73780 * A^2⌉₊ = 73781 := by
  have bound : A ≤ 1 + 50/(2:ℝ)^23 := by
    refine hu.trans ?_
    gcongr
    norm_num
  have up : 73780 * A^2 ≤ (73781:ℝ) := by
    calc
      _ ≤ 73780 * (1 + 50/(2:ℝ)^23)^2 := by
        have : 0 ≤ A := by linarith
        gcongr
      _ ≤ _ := by norm_num
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    norm_num
    exact up
  · have h : (73780:ℕ) < ⌈73780 * A^2⌉₊ := by
      rw [Nat.lt_ceil]
      norm_num
      exact hl.trans_le (le_abs_self _)
    exact h

end PQSP.Powers
