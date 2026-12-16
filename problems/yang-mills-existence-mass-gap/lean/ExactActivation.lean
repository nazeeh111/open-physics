import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebra in the exact endpoint lower bound. These lemmas do not formalize
the field hypotheses, operator domains, information theorem or limiting
arguments. The detector identities are on individual spectral values.
-/

namespace ExactActivation

/-- The measurement's missed fraction is a squared residual. -/
theorem detector_complement (x : ℝ) (hx : 0 ≤ x) :
    1 - 4*x/(1+x)^2 = (1-x)^2/(1+x)^2 := by
  have h : (1+x)^2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff h]
  ring

/-- False positives are bounded by the lowering weight. -/
theorem detector_upper (x : ℝ) (hx : 0 ≤ x) :
    4*x/(1+x)^2 ≤ 4*x := by
  have h : 0 < (1+x)^2 := sq_pos_of_pos (by linarith)
  apply (div_le_iff₀ h).mpr
  nlinarith only [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

/-- The exponent charged to the moving threshold and midpoint grid. -/
theorem interval_exponents (a b d : ℝ) (ha : 0 ≤ a)
    (hb : b = 4*a + 40) (hd : d = 4*b + 4*a + 40) :
    (a-b)/2 ≤ -10 ∧ b-d+(a+d)/2 ≤ -10 := by
  constructor <;> linarith

/-- A scalar spectral truncation can use a first absolute moment of
the squared-amplitude error to bound the amplitude error. -/
theorem amplitude (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    |x - y| * y ≤ |x^2 - y^2| := by
  rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hx hy)]
  rw [mul_comm |x-y| y]
  exact mul_le_mul_of_nonneg_right (show y ≤ x+y by linarith) (abs_nonneg (x-y))

/-- The entropy increments of successive conditional ensembles telescope.
Here S_i denotes the entropy averaged over prefixes of length i. -/
theorem prefix_gain (n : ℕ) (S : ℕ → ℝ) (a : ℝ)
    (h : ∀ i < n, a ≤ S i - S (i+1)) : n*a ≤ S 0 - S n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h₀ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h₁ := h k (Nat.lt_succ_self k)
    rw [Nat.cast_succ]
    linarith only [h₀, h₁]

/-- t times the mass contribution cancels while the detector and energy
errors cost only constants. -/
theorem endpoint_budget (t m b c a r : ℝ) (ht : 0 < t) :
    (b - c/t)*(m*t+a)-r-t*(m*b+c/t)
      = b*a-r-m*c-c-c*a/t := by
  have h' : c/t*t = c := div_mul_cancel₀ c ht.ne'
  have h'' := congrArg (fun z => m*z) h'
  rw [← div_mul_eq_mul_div]
  nlinarith only [h', h'']

#print axioms detector_complement
#print axioms detector_upper
#print axioms interval_exponents
#print axioms amplitude
#print axioms prefix_gain
#print axioms endpoint_budget

end ExactActivation
