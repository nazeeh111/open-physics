import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted two-dimensional norm comparison across exponent zero

For the state with diagonal entries `a,b`, the off-diagonal multiplier `r`
and the test matrix `X`, the order `p = -1/12` output has a strictly smaller
weighted spectral expression than the order `q = 1/8` input.
The matrix sandwich and its characteristic determinant are checked here.
The reduction from the abstract channel statement is a manuscript argument.

Writing τ and δ for trace and determinant, the larger eigenvalue dominates
each diagonal entry, and the smaller one is at least δ/τ. For the negative
order we bound the reciprocal eigenvalues from below by 1/τ and z/δ, where
z is the second diagonal entry. All root comparisons reduce to rational
inequalities.
-/

namespace QubitCapacity.Crossing

noncomputable section

/-- The real symmetric matrix with rows (x,y) and (y,z). -/
structure Block where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Block

variable (A : Block)

def mat : Matrix (Fin 2) (Fin 2) ℝ := !![A.x, A.y; A.y, A.z]

def tr : ℝ := A.x + A.z
def det : ℝ := A.x * A.z - A.y ^ 2
def gap : ℝ := √((A.x - A.z) ^ 2 + 4 * A.y ^ 2)
def lo : ℝ := (A.tr - A.gap) / 2
def hi : ℝ := (A.tr + A.gap) / 2

theorem sum : A.lo + A.hi = A.tr := by unfold lo hi; ring

theorem prod : A.lo * A.hi = A.det := by
  have h : A.gap ^ 2 = (A.x - A.z) ^ 2 + 4 * A.y ^ 2 :=
    Real.sq_sqrt (by positivity)
  unfold lo hi det tr
  linarith only [h]

/-- The two numbers used in the spectral sum are exactly the roots, with multiplicity. -/
theorem characteristic (u : ℝ) :
    Matrix.det (u • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A.mat) =
      (u - A.lo) * (u - A.hi) := by
  rw [Matrix.det_fin_two]
  simp [mat]
  have hs := A.sum
  have hp := A.prod
  unfold tr at hs
  unfold det at hp
  linear_combination u * hs - hp

theorem diag_le : A.x ≤ A.hi ∧ A.z ≤ A.hi := by
  have h : |A.x - A.z| ≤ A.gap := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  unfold hi tr
  constructor
  · linarith only [(le_abs_self _).trans h]
  · linarith only [(neg_le_abs _).trans h]

theorem positive (hx : 0 < A.x) (hd : 0 < A.det) : 0 < A.lo ∧ 0 < A.hi := by
  have hh := hx.trans_le A.diag_le.1
  exact ⟨pos_of_mul_pos_left (A.prod.symm ▸ hd) hh.le, hh⟩

/-- A lower bound for the eighth-root sum obtained without evaluating a square root. -/
theorem eighth {l h : ℝ} (hl : 0 ≤ l) (hh : 0 ≤ h) (hx : 0 < A.x) (hd : 0 < A.det)
    (h₁ : l ^ 8 * A.tr < A.det) (h₂ : h ^ 8 < A.x) :
    l + h < A.lo ^ ((8 : ℝ)⁻¹) + A.hi ^ ((8 : ℝ)⁻¹) := by
  obtain ⟨hlo, hhi⟩ := A.positive hx hd
  have ht : A.hi ≤ A.tr := by linarith only [A.sum, hlo]
  apply add_lt_add
  · rw [Real.lt_rpow_inv_iff_of_pos hl hlo.le (by norm_num),
      show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
    apply lt_of_mul_lt_mul_right _ hhi.le
    rw [A.prod]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hl 8)).trans_lt h₁
  · rw [Real.lt_rpow_inv_iff_of_pos hh hhi.le (by norm_num),
      show (8 : ℝ) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast]
    exact h₂.trans_le A.diag_le.1

/-- The negative power uses the reciprocal eigenvalues, in reverse order. -/
theorem twelfth {l h : ℝ} (hl : 0 < l) (hh : 0 < h) (hx : 0 < A.x) (hd : 0 < A.det)
    (h₁ : l ^ 12 * A.tr < 1) (h₂ : h ^ 12 * A.det < A.z) :
    l + h < A.lo ^ ((-12 : ℝ)⁻¹) + A.hi ^ ((-12 : ℝ)⁻¹) := by
  obtain ⟨hlo, hhi⟩ := A.positive hx hd
  have ht : A.hi ≤ A.tr := by linarith only [A.sum, hlo]
  have root {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hvu : v ^ 12 * u < 1) :
      v < u ^ ((-12 : ℝ)⁻¹) := by
    rw [Real.lt_rpow_inv_iff_of_neg hv hu (by norm_num), Real.rpow_neg hv.le,
      show (12 : ℝ) = ↑(12 : ℕ) by norm_num, Real.rpow_natCast]
    rw [← one_div, lt_div_iff₀ (by positivity), mul_comm]
    exact hvu
  rw [add_comm l]
  apply add_lt_add
  · apply root hh hlo
    apply lt_of_mul_lt_mul_right _ hhi.le
    rw [mul_assoc, A.prod, one_mul]
    exact h₂.trans_le A.diag_le.2
  · exact root hl hhi ((mul_le_mul_of_nonneg_left ht (pow_nonneg hl.le 12)).trans_lt h₁)

end Block

def t : ℝ := 10127 / 15000
def a : ℝ := (1 + t) / 2
def b : ℝ := (1 - t) / 2
def r : ℝ := t / a
def p : ℝ := -1 / 12
def q : ℝ := 1 / 8

theorem parameters :
    a = 25127 / 30000 ∧ b = 4873 / 30000 ∧ a + b = 1 ∧ 0 < a ∧ 0 < b ∧
    r = 20254 / 25127 ∧ 0 < r ∧ r ≤ 21 / 26 ∧ p < 0 ∧ 0 < q ∧
    (1 - q) / (1 - p) = 21 / 26 := by
  norm_num [a, b, t, r, p, q]

def X : Block := ⟨3/4, 1/4, 3/4⟩
def T (A : Block) : Block := ⟨A.x, r * A.y, A.z⟩

def sandwich (s : ℝ) (A : Block) : Block :=
  let u := a ^ (1 / (2*s))
  let v := b ^ (1 / (2*s))
  ⟨u * A.x * u, u * A.y * v, v * A.z * v⟩

/-- `D` is the diagonal matrix of state weights raised to the power 1/(2s). -/
theorem sandwich_matrix (s : ℝ) (A : Block) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ (1 / (2*s)), 0; 0, b ^ (1 / (2*s))]
    (sandwich s A).mat = D * A.mat * D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sandwich, Block.mat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Weighted spectral expression at a nonzero order for positive definite inputs. -/
def N (s : ℝ) (A : Block) : ℝ :=
  let B := sandwich s A
  (B.lo ^ s + B.hi ^ s) ^ (1 / s)

private theorem input_matrix : sandwich q X =
    ⟨a ^ 4 * (3/4) * a ^ 4, a ^ 4 * (1/4) * b ^ 4, b ^ 4 * (3/4) * b ^ 4⟩ := by
  unfold sandwich
  rw [show 1 / (2*q) = (↑(4 : ℕ) : ℝ) by norm_num [q],
    Real.rpow_natCast, Real.rpow_natCast]
  rfl

private theorem output_matrix : sandwich p (T X) =
    ⟨(a ^ 6)⁻¹ * (3/4) * (a ^ 6)⁻¹, (a ^ 6)⁻¹ * (r * (1/4)) * (b ^ 6)⁻¹,
     (b ^ 6)⁻¹ * (3/4) * (b ^ 6)⁻¹⟩ := by
  unfold sandwich
  rw [show 1 / (2*p) = -(↑(6 : ℕ) : ℝ) by norm_num [p],
    Real.rpow_neg (show 0 ≤ a by norm_num [a, t]),
    Real.rpow_neg (show 0 ≤ b by norm_num [b, t]), Real.rpow_natCast, Real.rpow_natCast]
  rfl

private theorem input_pos : 0 < (sandwich q X).x ∧ 0 < (sandwich q X).det := by
  rw [input_matrix]
  norm_num [Block.det, a, b, t]

private theorem output_pos : 0 < (sandwich p (T X)).x ∧ 0 < (sandwich p (T X)).det := by
  rw [output_matrix]
  norm_num [Block.det, r, a, b, t]

/-- Both test matrices and both weighted matrices have strictly positive spectra. -/
theorem test_positive :
    (0 < X.lo ∧ 0 < X.hi) ∧ (0 < (T X).lo ∧ 0 < (T X).hi) ∧
    (0 < (sandwich q X).lo ∧ 0 < (sandwich q X).hi) ∧
    (0 < (sandwich p (T X)).lo ∧ 0 < (sandwich p (T X)).hi) := by
  refine ⟨X.positive ?_ ?_, (T X).positive ?_ ?_,
    (sandwich q X).positive input_pos.1 input_pos.2,
    (sandwich p (T X)).positive output_pos.1 output_pos.2⟩ <;>
    norm_num [Block.det, X, T, r, a, t]

theorem input_lower : 735 / 1000 < N q X := by
  have h := (sandwich q X).eighth (l := 15440/100000) (h := 80798/100000)
    (by norm_num) (by norm_num) input_pos.1 input_pos.2
    (by rw [input_matrix]; norm_num [Block.tr, Block.det, a, b, t])
    (by rw [input_matrix]; norm_num [a, t])
  change 735 / 1000 < ((sandwich q X).lo ^ q + (sandwich q X).hi ^ q) ^ (1 / q)
  rw [show 1 / q = (↑(8 : ℕ) : ℝ) by norm_num [q], Real.rpow_natCast]
  have hq : q = (8 : ℝ)⁻¹ := by simp [q]
  rw [← hq] at h
  exact lt_trans (by norm_num) (pow_lt_pow_left₀ h (by norm_num) (by decide : 8 ≠ 0))

theorem output_upper : N p (T X) < 705 / 1000 := by
  have h := (sandwich p (T X)).twelfth (l := 16637/100000) (h := 86326/100000)
    (by norm_num) (by norm_num) output_pos.1 output_pos.2
    (by rw [output_matrix]; norm_num [Block.tr, a, b, t])
    (by rw [output_matrix]; norm_num [Block.det, r, a, b, t])
  have hp : p = (-12 : ℝ)⁻¹ := by norm_num [p]
  rw [← hp] at h
  change ((sandwich p (T X)).lo ^ p + (sandwich p (T X)).hi ^ p) ^ (1 / p) < 705 / 1000
  rw [show 1 / p = -(↑(12 : ℕ) : ℝ) by norm_num [p]]
  refine lt_trans (Real.rpow_lt_rpow_of_neg (by norm_num) h (by norm_num)) ?_
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  norm_num

theorem crossing :
    N p (T X) < 705 / 1000 ∧ (705 : ℝ) / 1000 < 735 / 1000 ∧ 735 / 1000 < N q X :=
  ⟨output_upper, by norm_num, input_lower⟩

theorem counterexample : ¬ N q X ≤ N p (T X) :=
  not_le.mpr (crossing.1.trans (crossing.2.1.trans crossing.2.2))

end

end QubitCapacity.Crossing
