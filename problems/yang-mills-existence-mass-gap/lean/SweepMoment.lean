import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace SweepMoment

open scoped BigOperators
open Polynomial

/-- A linear observable on a real vector space has the same value on all
monomials up to n. Testing the operator against any polynomial of that degree
then gives exactly its scalar evaluation at one times the common moment. -/
theorem polynomial_moment {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (g : V) (L : V →ₗ[ℝ] ℝ) (n : ℕ) (moment : ℝ)
    (flat : ∀ j ≤ n, L ((T ^ j) g) = moment)
    (p : Polynomial ℝ) (degree : p.natDegree ≤ n) :
    L ((aeval T p) g) = p.eval 1 * moment := by
  rw [aeval_endomorphism, eval_eq_sum]
  simp only [Polynomial.sum_def, map_sum, map_smul, smul_eq_mul, one_pow, mul_one,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [flat j ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans degree)]

/-- Factoring the finite conditional product law replaces the expectation of
two observables on disjoint interiors by the product of their conditional
means, integrated against the exterior law. -/
theorem conditional_product {Z A B : Type*} [Fintype Z] [Fintype A] [Fintype B]
    (rho : Z → ℝ) (mu : Z → A → ℝ) (nu : Z → B → ℝ)
    (f : Z → A → ℝ) (g : Z → B → ℝ) :
    ∑ z, rho z * (∑ a, ∑ b, (mu z a * nu z b) * (f z a * g z b)) =
      ∑ z, rho z * ((∑ a, mu z a * f z a) * ∑ b, nu z b * g z b) := by
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Resampling the right interior conditional on the exterior changes its
observable by a residual orthogonal to every left-interior observable. -/
theorem conditional_residual {Z A B : Type*} [Fintype Z] [Fintype A] [Fintype B]
    (rho : Z → ℝ) (mu : Z → A → ℝ) (nu : Z → B → ℝ)
    (prob : ∀ z, ∑ b, nu z b = 1) (f : Z → A → ℝ) (g : Z → B → ℝ) :
    ∑ z, rho z * (∑ a, ∑ b, (mu z a * nu z b) *
      (f z a * (g z b - ∑ j, nu z j * g z j))) = 0 := by
  rw [conditional_product rho mu nu f (fun z b => g z b - ∑ j, nu z j * g z j)]
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, prob]

/-- Vanishing single-sweep residuals telescope to a polynomial identity;
the polynomial is evaluated by the endomorphism algebra homomorphism. -/
theorem polynomial_of_residuals {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (g : V) (L : V →ₗ[ℝ] ℝ) (n : ℕ)
    (cancel : ∀ j < n, L (((T ^ j) g) - T ((T ^ j) g)) = 0)
    (p : Polynomial ℝ) (degree : p.natDegree ≤ n) :
    L ((aeval T p) g) = p.eval 1 * L g := by
  apply polynomial_moment T g L n (L g) _ p degree
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h := cancel j (Nat.lt_of_succ_le hj)
    rw [map_sub, sub_eq_zero] at h
    rw [pow_succ', Module.End.mul_apply, ← h]
    exact ih (Nat.le_of_succ_le hj)

#print axioms polynomial_moment
#print axioms conditional_product
#print axioms conditional_residual
#print axioms polynomial_of_residuals
end SweepMoment
