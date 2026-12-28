import PQSP.Contacts

/-! Integer rounding and quadratic costs for loads distributed over several
sites. Analytic root counts and the potential maximum principle are separate. -/

noncomputable section
namespace PQSP.Spread
open Finset

section transfer
variable {ι : Type*} (s : Finset ι) (a : ι → ℝ)

/-- The penalty of a uniform change of total t is t^2, independently
of the number J of sites. This identity includes the cross term. -/
theorem penalty (t : ℝ) (h : 0 < s.card) :
    (s.card : ℝ) * (∑ i ∈ s, (a i + t / s.card)^2) =
    (s.card : ℝ) * (∑ i ∈ s, (a i)^2) +
      2*t * (∑ i ∈ s, a i) + t^2 := by
  have hn : (s.card : ℝ) ≠ 0 := by positivity
  simp_rw [add_sq]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  field_simp
  ring

/-- Shifting every site equally realizes the prescribed total exactly. -/
theorem total (q : ℝ) (h : 0 < s.card) :
    (∑ i ∈ s, (a i + (q - ∑ j ∈ s, a j) / (s.card : ℝ))) = q := by
  have hn : (s.card : ℝ) ≠ 0 := by positivity
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]
  ring

/-- A bound on the adjusted and true values forces small loads. -/
theorem load (J u v d M : ℝ) (hj : 0 < J)
    (hm : |u| ≤ M) (ha : |v| ≤ M) (h : u - J*d = v) :
    |d| ≤ 2*M / J := by
  rw [le_div_iff₀ hj, mul_comm, show J * |d| = |J*d| by rw [abs_mul, abs_of_pos hj]]
  rw [show J * d = u-v by linarith]
  exact (abs_sub _ _).trans (by linarith)

end transfer

/-- Upper and lower comparisons in a single statement. A negative load
uses the upper comparison. This needs no stationarity after the change. -/
theorem mean_bound (J v d lo hi : ℝ) (hj : 0 ≤ J)
    (bot : lo ≤ v - J*d) (top : v - J*d ≤ hi) :
    (d ≤ 0 → v ≤ hi) ∧ (0 ≤ d → lo ≤ v) := by
  constructor
  · intro hd
    linarith [mul_nonpos_of_nonneg_of_nonpos hj hd]
  · intro hd
    linarith [mul_nonneg hj hd]

/-- If the requested increment has modulus
below one, rounding two consecutive prefixes the same way allows
only changes by -2, 0 or 2. -/
theorem choices (x e f : ℝ) (z : ℤ) (hx : |x| < 1)
    (he : 0 ≤ e ∧ e < 2) (hf : 0 ≤ f ∧ f < 2)
    (h : 2*(z : ℝ) = x + f - e) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  rw [abs_lt] at hx
  have low : (-2 : ℝ) < z := by linarith
  have high : (z : ℝ) < 2 := by linarith
  have a : (-2 : ℤ) < z := by exact_mod_cast low
  have b : z < (2 : ℤ) := by exact_mod_cast high
  omega

/-- Prefix errors determine the sign of the remaining first moment.
The two outer prefix errors are zero. -/
theorem moment (n : ℕ) (e x : ℕ → ℝ)
    (left : e 0 = 0) (right : e n = 0)
    (nonneg : ∀ i < n, 0 ≤ e i) (ordered : Monotone x) :
    (∑ i ∈ range n, (e (i+1) - e i) * x (i+1)) ≤ 0 := by
  calc
    _ ≤ ∑ i ∈ range n, (e (i+1)*x (i+1) - e i*x i) := by
      refine sum_le_sum fun i hi => ?_
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ordered (Nat.le_succ i)) (nonneg i (mem_range.mp hi))) _
    _ = e n * x n - e 0 * x 0 :=
      sum_range_sub (fun j => e j*x j) n
    _ = 0 := by simp only [left, right, zero_mul, sub_zero]

/-- The square-root term after balancing the spacings. -/
theorem scales (T L H d b : ℝ) (hT : 0 < T) (hL : 0 < L) (hd : 0 < d)
    (step : H*d = L) (budget : L*b = T*d^4) :
    H * Real.sqrt (b / (T*L)) = d := by
  have hH : 0 < H := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hd)]
  have hb : 0 < b := by
    by_contra! h
    have p : 0 < T * d^4 := by positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL) h]
  have k : (H * Real.sqrt (b / (T*L)))^2 = d^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [show H = L/d from (eq_div_iff hd.ne').2 step]
    field_simp
    linear_combination L * budget
  nlinarith [show 0 < H * Real.sqrt (b / (T*L)) by positivity]

end PQSP.Spread
