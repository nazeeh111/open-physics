import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix identities for the lower bound

All norms here are operator norms for the complex Euclidean space on a finite
basis. The charge is a sum of pairwise anticommuting Hermitian involutions.
A nonzero matrix whose columns are common eigenvectors of the products of
matched terms certifies saturation of the triangle inequality.
-/

noncomputable section

namespace Battery.Witness

open Finset Matrix
open scoped Matrix.L2OpNorm

variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
local notation "M" => Matrix β β ℂ

/-- Expand the square by inserting one term at a time. -/
theorem clifford_square (C : ι → M) (hsq : ∀ i, C i * C i = 1)
    (hac : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) :
    (∑ i, C i) * (∑ i, C i) = Fintype.card ι • (1 : M) := by
  classical
  suffices ∀ s : Finset ι, (∑ i ∈ s, C i) * (∑ i ∈ s, C i) = s.card • (1 : M) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have cross : C i * (∑ j ∈ s, C j) = -((∑ j ∈ s, C j) * C i) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      exact sum_congr rfl fun j hj => hac i j (by rintro rfl; exact hi hj)
    rw [sum_insert hi, add_mul, mul_add, mul_add, hsq, cross, ih,
      card_insert_of_not_mem hi, add_nsmul, one_nsmul]
    abel

omit [DecidableEq β] in
/-- In the commutator only pairs with matching indices survive. -/
theorem commutator_eq (B C : ι → M)
    (hsame : ∀ i, C i * B i = -(B i * C i))
    (hdiff : ∀ i j, i ≠ j → B i * C j = C j * B i) :
    (∑ i, B i) * (∑ i, C i) - (∑ i, C i) * (∑ i, B i) =
      (2 : ℂ) • ∑ i, B i * C i := by
  classical
  rw [sum_mul, mul_sum, ← sum_sub_distrib, smul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_mul, ← sum_sub_distrib, sum_eq_single i]
  · rw [hsame, sub_neg_eq_add, two_smul]
  · intro j _ hji
    rw [hdiff i j (Ne.symm hji), sub_self]
  · simp

theorem norm_involution [Nonempty β] (A : M) (hstar : star A = A) (hsq : A * A = 1) : ‖A‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [← Matrix.star_eq_conjTranspose, hstar, hsq, norm_one] at h
  nlinarith [norm_nonneg A]

theorem clifford_norm [Nonempty β] (C : ι → M) (hstar : ∀ i, star (C i) = C i)
    (hsq : ∀ i, C i * C i = 1) (hac : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) :
    ‖∑ i, C i‖ = Real.sqrt (Fintype.card ι) := by
  have hs : star (∑ i, C i) = ∑ i, C i := by rw [star_sum]; simp_rw [hstar]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (∑ i, C i)
  rw [← Matrix.star_eq_conjTranspose, hs, clifford_square C hsq hac,
    ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, norm_one, mul_one, Complex.norm_natCast,
    ← sq] at h
  rw [h, Real.sqrt_sq (norm_nonneg _)]

/-- A common eigenmatrix with eigenvalue `I` gives the matching norm lower bound. -/
theorem joint_norm (T : ι → M) (W : M) (hne : W ≠ 0)
    (hT : ∀ i, ‖T i‖ ≤ 1) (heig : ∀ i, T i * W = Complex.I • W) :
    ‖∑ i, T i‖ = (Fintype.card ι : ℝ) := by
  apply le_antisymm
  · calc
      _ ≤ ∑ i, ‖T i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ => hT i
      _ = _ := by simp
  · have h := Matrix.l2_opNorm_mul (∑ i, T i) W
    rw [sum_mul] at h
    simp_rw [heig] at h
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, norm_smul,
      Complex.norm_natCast, norm_smul, Complex.norm_I, one_mul] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hne)

theorem commutator_norm (B C : ι → M) (W : M) (hne : W ≠ 0)
    (hB : ∀ i, ‖B i‖ = 1) (hC : ∀ i, ‖C i‖ = 1)
    (hsame : ∀ i, C i * B i = -(B i * C i))
    (hdiff : ∀ i j, i ≠ j → B i * C j = C j * B i)
    (heig : ∀ i, (B i * C i) * W = Complex.I • W) :
    ‖(∑ i, B i) * (∑ i, C i) - (∑ i, C i) * (∑ i, B i)‖ =
      2 * (Fintype.card ι : ℝ) := by
  have hT (i : ι) : ‖B i * C i‖ ≤ 1 := by
    simpa [hB, hC] using Matrix.l2_opNorm_mul (B i) (C i)
  rw [commutator_eq B C hsame hdiff, norm_smul, joint_norm _ W hne hT heig]
  norm_num

end Battery.Witness
