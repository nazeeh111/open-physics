import Battery.CyclePauli
import Battery.WitnessNorm
import Mathlib.Data.Matrix.Kronecker

/-!
# Matched products and the vectorized identity

For a Hermitian involution T the tensor T ⊗ Tᵀ fixes the vectorized
identity. Every matched product has the same eigenvector, giving the
full triangle-inequality lower bound in operator norm.
-/

noncomputable section
open Finset Matrix
open scoped Kronecker Matrix.L2OpNorm

namespace Battery.Cycle

open Witness (Edge Aux)

section Bell

variable {α : Type}
local notation "M" => Matrix α α ℂ

lemma kron_star (P Q : M) : star (P ⊗ₖ Q) = star P ⊗ₖ star Q := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.star_eq_conjTranspose, mul_comm]

lemma kron_neg_left (P Q : M) : (-P) ⊗ₖ Q = -(P ⊗ₖ Q) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp

lemma kron_neg_right (P Q : M) : P ⊗ₖ (-Q) = -(P ⊗ₖ Q) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp

lemma star_transpose (P : M) : star Pᵀ = (star P)ᵀ := by
  ext x y
  rfl

variable [DecidableEq α]

def bell (α : Type) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

theorem bell_nonzero [Nonempty α] : bell α ≠ 0 := by
  obtain ⟨x⟩ : Nonempty α := inferInstance
  intro h
  have he := congrArg (fun A : Matrix (α × α) (α × α) ℂ => A (x,x) (x,x)) h
  simp [bell] at he

theorem bell_fixed [Fintype α] (A : M) (h : A * A = 1) :
    (A ⊗ₖ Aᵀ) * bell α = bell α := by
  ext ⟨x,y⟩ q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bell, of_apply, kronecker_apply, transpose_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, if_true]
  rw [← Matrix.mul_apply, h, Matrix.one_apply]

end Bell

variable {ι : Type} [LinearOrder ι] [Fintype ι]

abbrev Joint (ι : Type) [LinearOrder ι] :=
  Matrix (Aux ι × Aux ι) (Aux ι × Aux ι) ℂ

def B (i : ι) : Joint ι := P i ⊗ₖ (1 : Mat ι)

variable (u : Assignment ι)

def C (i : ι) : Joint ι := D u i ⊗ₖ (T u i)ᵀ

theorem B_star (i : ι) : star (B i) = B i := by
  rw [B, kron_star, P_star, star_one]

theorem C_star (i : ι) : star (C u i) = C u i := by
  rw [C, kron_star, D_star, star_transpose, T_star]

theorem B_square (i : ι) : B i * B i = 1 := by
  rw [B, ← mul_kronecker_mul, P_square, one_mul, one_kronecker_one]

theorem C_square (i : ι) : C u i * C u i = 1 := by
  rw [C, ← mul_kronecker_mul, D_square, ← Matrix.transpose_mul, T_square,
    transpose_one, one_kronecker_one]

theorem C_anti (i j : ι) (h : i ≠ j) : C u i * C u j = -(C u j * C u i) := by
  rw [C, C, ← mul_kronecker_mul, ← mul_kronecker_mul, DD u i j h,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, T_anti u j i h.symm,
    transpose_neg, kron_neg_right]

theorem CB (i : ι) : C u i * B i = -(B i * C u i) := by
  rw [B, C, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
    DP, kron_neg_left]

theorem BC (i j : ι) (h : i ≠ j) : B i * C u j = C u j * B i := by
  rw [B, C, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one,
    DP_ne u j i h.symm]

theorem positive_sector (i : ι) : B i * C u i * bell (Aux ι) = Complex.I • bell (Aux ι) := by
  have he : P i * D u i = Complex.I • T u i := by
    rw [T, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [B, C, ← mul_kronecker_mul, one_mul, he, smul_kronecker, smul_mul_assoc,
    bell_fixed _ (T_square u i)]

theorem charge_norm : ‖∑ i, C u i‖ = Real.sqrt (Fintype.card ι) :=
  Witness.clifford_norm _ (C_star u) (C_square u) (C_anti u)

theorem comm_norm :
    ‖(∑ i : ι, B i) * (∑ i, C u i) - (∑ i, C u i) * (∑ i : ι, B i)‖ =
      2 * (Fintype.card ι : ℝ) :=
  Witness.commutator_norm B (C u) _ bell_nonzero
    (fun i => Witness.norm_involution _ (B_star i) (B_square i))
    (fun i => Witness.norm_involution _ (C_star u i) (C_square u i))
    (CB u) (BC u) (positive_sector u)

end Battery.Cycle
