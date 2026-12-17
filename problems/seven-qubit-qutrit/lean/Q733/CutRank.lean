import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

/-! The rank bound for three mutually orthogonal real-linear columns.
All cross terms use the ordinary transpose, after putting conjugation
in the second family of matrices. -/

namespace Q733.CutRank
noncomputable section
open Matrix Module
open scoped Matrix
set_option maxHeartbeats 800000

variable {K : Type*} [Field K] {r n : ℕ}
abbrev Rect (K : Type*) (r n : ℕ) := Matrix (Fin r) (Fin n) K
abbrev Sub (K : Type*) [Field K] (r : ℕ) := Submodule K (Fin r → K)

def cols (A : Rect K r n) : Sub K r := LinearMap.range A.mulVecLin

def juxtapose (A B : Rect K r n) :
    Matrix (Fin r) (Fin n ⊕ Fin n) K := fun i => Sum.elim (A i) (B i)

lemma juxtapose_apply (A B : Rect K r n) (v : Fin n ⊕ Fin n → K) :
    (juxtapose A B).mulVecLin v =
    A.mulVecLin (v ∘ Sum.inl) + B.mulVecLin (v ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec, dotProduct, juxtapose, Fintype.sum_sum_type]

lemma join_rank (A B : Rect K r n) :
    (juxtapose A B).rank = finrank K ↥(cols A ⊔ cols B) := by
  have h : LinearMap.range (juxtapose A B).mulVecLin = cols A ⊔ cols B := by
    ext x
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_, ⟨v ∘ Sum.inl,rfl⟩, _, ⟨v ∘ Sum.inr,rfl⟩, (juxtapose_apply A B v).symm⟩
    · rintro ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩
      exact ⟨Sum.elim v w,juxtapose_apply A B _⟩
  rw [Matrix.rank, h]

theorem skew_join (A B : Rect K r n) (h : A * Bᵀ + B * Aᵀ = 0) :
    finrank K ↥(cols A ⊔ cols B) ≤ n := by
  have H : juxtapose A B * (juxtapose B A)ᵀ = 0 := by
    rw [← h]
    ext i j
    simp [Matrix.mul_apply, juxtapose, Fintype.sum_sum_type]
  have e := Matrix.rank_add_rank_le_card_of_mul_eq_zero H
  rw [Matrix.rank_transpose, join_rank, join_rank, sup_comm (cols B), Fintype.card_sum,
    Fintype.card_fin] at e
  omega

theorem diagonal (A B : Rect K r n) :
    (A * Bᵀ + B * Aᵀ).rank ≤ finrank K ↥(cols A ⊔ cols B) := by
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  exact Submodule.mem_sup.mpr ⟨_, ⟨Bᵀ *ᵥ v, rfl⟩, _, ⟨Aᵀ *ᵥ v, rfl⟩, rfl⟩

lemma join_triangle (A B C : Sub K r) :
    finrank K ↥(A ⊔ C) + finrank K B ≤ finrank K ↥(A ⊔ B) + finrank K ↥(B ⊔ C) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) (B ⊔ C)
  rw [← h]
  apply Nat.add_le_add
  · exact Submodule.finrank_mono (sup_le_sup le_sup_left le_sup_right)
  · exact Submodule.finrank_mono (le_inf le_sup_right le_sup_left)

lemma chain (A B C D : Sub K r)
    (h : finrank K ↥(A ⊔ B) ≤ n) (k : finrank K ↥(B ⊔ C) ≤ n)
    (l : finrank K ↥(C ⊔ D) ≤ n) :
    finrank K ↥(A ⊔ D) + finrank K B + finrank K C ≤ 3*n := by
  have s := join_triangle A B C
  have t := join_triangle A C D
  omega

theorem three_columns (A B : Fin 3 → Rect K r n) {q : ℕ}
    (hd : ∀ i, q ≤ (A i * (B i)ᵀ + B i * (A i)ᵀ).rank)
    (hk : ∀ i j, i ≠ j → A i * (B j)ᵀ + B j * (A i)ᵀ = 0) :
    2*q ≤ 3*n := by
  have u (i) : q ≤ finrank K ↥(cols (A i) ⊔ cols (B i)) :=
    le_trans (hd i) (diagonal _ _)
  have v (i) : q ≤ finrank K (cols (A i)) + finrank K (cols (B i)) := by
    have a := Submodule.finrank_sup_add_finrank_inf_eq (cols (A i)) (cols (B i))
    have b := u i
    omega
  have c (i j : Fin 3) (h : i ≠ j) := skew_join _ _ (hk i j h)
  have d (i j : Fin 3) (h : i ≠ j) :
      finrank K ↥(cols (B i) ⊔ cols (A j)) ≤ n := by
    rw [sup_comm]
    exact c _ _ h.symm
  have t := chain _ _ _ _ (c 0 1 (by decide)) (d 1 2 (by decide)) (c 2 0 (by decide))
  have s := chain _ _ _ _ (c 0 2 (by decide)) (d 2 1 (by decide)) (c 1 0 (by decide))
  have e := u 0
  have f := v 1
  have g := v 2
  omega

theorem four_qubits (A : Fin 3 → Rect ℂ 16 8) (M : Matrix (Fin 16) (Fin 16) ℂ)
    (hd : ∀ i, A i * (A i)ᴴ + (A i * (A i)ᴴ)ᵀ = M)
    (hk : ∀ i j, i ≠ j → A i * (A j)ᴴ + (A i * (A j)ᴴ)ᵀ = 0) :
    M.rank ≤ 12 := by
  have h := three_columns A (fun i => ((A i)ᴴ)ᵀ) (q := M.rank)
    (by intro i; simpa only [transpose_transpose, transpose_mul, hd] using
      (show M.rank ≤ (A i * (A i)ᴴ + (A i * (A i)ᴴ)ᵀ).rank by rw [hd]))
    (by intro i j hij; simpa only [transpose_transpose, transpose_mul] using hk i j hij)
  omega

end
end Q733.CutRank
