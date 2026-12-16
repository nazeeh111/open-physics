import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Finite polynomial identities in "Short-distance stress correlations
and spectral thresholds". The analytic infinite-product limit and
the field-theoretic claims are separate from this algebraic coverage.
-/
namespace StressJets
open Polynomial

theorem moment_count (N : ℕ) :
    2 * (∑ j ∈ Finset.range N, (j + 2)) = N*(N+3) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

noncomputable def euler (p : ℚ[X]) := X * derivative p

theorem order_loss {p q : ℚ[X]} {n : ℕ}
    (h : q^n ∣ p) (l : ℕ) : q^(n-l) ∣ euler^[l] p := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [Nat.sub_succ, Function.iterate_succ_apply', euler]
    exact (pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left _

theorem euler_zero {p : ℚ[X]} {x : ℚ} {k l : ℕ}
    (h : (X-C x)^(k+1) ∣ p) (hl : l ≤ k) :
    eval x (euler^[l] p) = 0 := by
  obtain ⟨g,hg⟩ := order_loss h l
  have hn : k+1-l ≠ 0 := (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hl)).ne'
  rw [hg, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow hn, zero_mul]

theorem finite_product_zero (a : ℕ → ℚ) (N k l : ℕ)
    (hk : k ∈ Finset.range N) (hl : l ≤ k+1) :
    eval (a k) (euler^[l] (∏ j ∈ Finset.range N, (X-C (a j))^(j+2))) = 0 := by
  exact euler_zero (Finset.dvd_prod_of_mem (fun j => (X-C (a j))^(j+2)) hk) hl

theorem euler_monomial (a : ℚ) (j : ℕ) :
    euler (C a * X^j) = C (a * (j : ℚ)) * X^j := by
  rw [euler, derivative_C_mul_X_pow]
  cases j with
  | zero => simp
  | succ j => rw [Nat.succ_sub_one, pow_succ]; ring

theorem iterate_expansion (a : ℕ → ℚ) (I : Finset ℕ) (l : ℕ) :
    euler^[l] (∑ j ∈ I, C (a j) * X^j) =
       ∑ j ∈ I, C (a j * (j:ℚ)^l) * X^j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, euler, derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [pow_succ, ← mul_assoc]
    exact euler_monomial (a j * (j:ℚ)^l) j

theorem finite_moment_identity (a : ℕ → ℚ) (I : Finset ℕ) (x : ℚ) (k l : ℕ)
    (h : (X-C x)^(k+1) ∣ ∑ j ∈ I, C (a j) * X^j) (hl : l ≤ k) :
    ∑ j ∈ I, a j * (j:ℚ)^l * x^j = 0 := by
  have h0 := euler_zero h hl
  rw [iterate_expansion, eval_finset_sum] at h0
  simpa only [eval_mul, eval_C, eval_pow, eval_X] using h0

theorem heat_constant : ((362880 : ℚ) / 4) * (4/63) = 5760 := by norm_num

#print axioms moment_count
#print axioms order_loss
#print axioms euler_zero
#print axioms finite_product_zero
#print axioms euler_monomial
#print axioms iterate_expansion
#print axioms finite_moment_identity
#print axioms heat_constant

end StressJets
