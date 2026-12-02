import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! A finite conditional kernel takes functions on the right boundary to
functions on the left. All functions and probabilities are real-valued. -/
namespace WallContraction

open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Summing conditional expectations against the left marginal gives the
right marginal expectation. -/
theorem mean_preserved (mu : X → ℝ) (nu : Y → ℝ) (K : X → Y → ℝ)
    (marginal : ∀ y, ∑ x, mu x * K x y = nu y) (f : Y → ℝ) :
    ∑ x, mu x * (∑ y, K x y * f y) = ∑ y, nu y * f y := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, marginal]

/-- A kernel dominating a constant fraction of its right marginal contracts
centered real L² functions by at least that fraction in norm. The squared
estimate includes c = 1 without dividing by the residual mass. -/
theorem minorization_sum_sq (mu : X → ℝ) (nu : Y → ℝ) (K : X → Y → ℝ)
    (c : ℝ)
    (mu_nonneg : ∀ x, 0 ≤ mu x) (mu_mass : ∑ x, mu x = 1)
    (nu_mass : ∑ y, nu y = 1)
    (row : ∀ x, ∑ y, K x y = 1)
    (marginal : ∀ y, ∑ x, mu x * K x y = nu y)
    (minor : ∀ x y, c * nu y ≤ K x y)
    (f : Y → ℝ) (centered : ∑ y, nu y * f y = 0) :
    ∑ x, mu x * (∑ y, K x y * f y) ^ 2 ≤
      (1 - c) ^ 2 * ∑ y, nu y * f y ^ 2 := by
  let R (x : X) (y : Y) := K x y - c * nu y
  have rpos (x : X) (y : Y) : 0 ≤ R x y := sub_nonneg.mpr (minor x y)
  have rrow (x : X) : ∑ y, R x y = 1 - c := by
    simp [R, Finset.sum_sub_distrib, ← Finset.mul_sum, nu_mass, row]
  have rcol (y : Y) : ∑ x, mu x * R x y = (1 - c) * nu y := by
    simp only [R, mul_sub, Finset.sum_sub_distrib, marginal, ← Finset.sum_mul, mu_mass,
      one_mul, sub_mul]
  have unchanged (x : X) : ∑ y, R x y * f y = ∑ y, K x y * f y := by
    simp only [R, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      centered, mul_zero, sub_zero]
  have jensen (x : X) : (∑ y, K x y * f y) ^ 2 ≤ (1 - c) * ∑ y, R x y * f y ^ 2 := by
    rw [← unchanged, ← rrow x]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun y _ => rpos x y
    · exact fun y _ => mul_nonneg (rpos x y) (sq_nonneg _)
    · intro y _
      ring
  calc
    _ ≤ ∑ x, mu x * ((1 - c) * ∑ y, R x y * f y ^ 2) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (jensen x) (mu_nonneg x))
    _ = (1 - c) * ∑ x, mu x * (∑ y, R x y * f y ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (1 - c) * ∑ y, ((1 - c) * nu y) * f y ^ 2 := by
      rw [mean_preserved mu (fun y => (1 - c) * nu y) R rcol (fun y => f y ^ 2)]
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, pow_two]
      ring

/-- A finite Markov transition with prescribed left and right probability laws. -/
structure BoundaryKernel (X Y : Type*) [Fintype X] [Fintype Y] where
  mu : X → ℝ
  nu : Y → ℝ
  K : X → Y → ℝ
  left_nonneg : ∀ x, 0 ≤ mu x
  right_nonneg : ∀ y, 0 ≤ nu y
  kernel_nonneg : ∀ x y, 0 ≤ K x y
  left_probability : ∑ x, mu x = 1
  right_probability : ∑ y, nu y = 1
  rows_probability : ∀ x, ∑ y, K x y = 1
  marginal : ∀ y, ∑ x, mu x * K x y = nu y

/-- On the centered subspaces the conditional expectation preserves zero
mean and has weighted L² norm at most (1-c) times the input norm. -/
theorem minorization_l2 (B : BoundaryKernel X Y) (c : ℝ) (hc : c ∈ Set.Icc 0 1)
    (minor : ∀ x y, c * B.nu y ≤ B.K x y)
    (f : Y → ℝ) (centered : ∑ y, B.nu y * f y = 0) :
    (∑ x, B.mu x * ∑ y, B.K x y * f y) = 0 ∧
    Real.sqrt (∑ x, B.mu x * (∑ y, B.K x y * f y) ^ 2) ≤
      (1 - c) * Real.sqrt (∑ y, B.nu y * f y ^ 2) := by
  constructor
  · exact (mean_preserved B.mu B.nu B.K B.marginal f).trans centered
  · have h := minorization_sum_sq B.mu B.nu B.K c B.left_nonneg B.left_probability
        B.right_probability B.rows_probability B.marginal minor f centered
    have hs := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hc.2)] at hs

/-- Conditional expectation acting on real boundary data. -/
noncomputable def transfer (B : BoundaryKernel X Y) (f : Y → ℝ) (x : X) : ℝ :=
  ∑ y, B.K x y * f y

/-- For a stationary finite kernel the same centered contraction iterates
at every discrete time, including time zero. -/
theorem iterated_l2 (B : BoundaryKernel X X) (same : B.mu = B.nu)
    (c : ℝ) (hc : c ∈ Set.Icc 0 1) (minor : ∀ x y, c * B.nu y ≤ B.K x y)
    (f : X → ℝ) (centered : ∑ y, B.nu y * f y = 0) (n : ℕ) :
    (∑ x, B.nu x * ((transfer B)^[n] f) x) = 0 ∧
    Real.sqrt (∑ x, B.nu x * (((transfer B)^[n] f) x) ^ 2) ≤
      (1 - c) ^ n * Real.sqrt (∑ y, B.nu y * f y ^ 2) := by
  induction n with
  | zero => simpa using centered
  | succ n ih =>
    obtain ⟨hz, hn⟩ := minorization_l2 B c hc minor ((transfer B)^[n] f) ih.1
    rw [same] at hz hn
    rw [Function.iterate_succ_apply']
    refine ⟨hz, hn.trans ?_⟩
    simpa only [pow_succ', mul_assoc] using
      mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hc.2)

#print axioms mean_preserved
#print axioms minorization_sum_sq
#print axioms minorization_l2
#print axioms iterated_l2
end WallContraction
