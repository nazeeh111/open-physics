import CQC.CoverSpectrum

/-! Positive inertia by compression to the strictly positive coordinate subspace. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Pos (a : ι → ℝ) := {i // 0 < a i}
def number (a : ι → ℝ) := Fintype.card (Pos a)

theorem restricted (a : ι → ℝ) :
    ((diagR a).submatrix (Subtype.val : Pos a → ι) Subtype.val).PosDef := by
  have h : (diagR a).submatrix (Subtype.val : Pos a → ι) Subtype.val =
      diagR (fun i : Pos a => a i) := by
    ext i j : 1
    by_cases e : i = j
    · subst j
      simp [diagR]
    simp [diagR,diagonal_apply,e,show i.val ≠ j.val from mt Subtype.ext e]
  rw [h]
  exact PosDef.diagonal (fun i => Complex.pos_iff.mpr ⟨i.property,rfl⟩)

theorem nonpositive (a : ι → ℝ) (v : ι → ℂ) (h : ∀ i, 0 < a i → v i = 0) :
    (star v ⬝ᵥ (diagR a *ᵥ v)).re ≤ 0 := by
  rw [dotProduct, Complex.re_sum]
  apply sum_nonpos
  intro i _
  rw [diagR, mulVec_diagonal,Pi.star_apply,mul_left_comm]
  change ((a i : ℂ)*(conj (v i)*v i)).re ≤ _
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases le_or_gt (a i) 0 with e|e
  · exact mul_nonpos_of_nonpos_of_nonneg e (Complex.normSq_nonneg _)
  simp [h i e]

omit [DecidableEq κ] in
theorem dimension (a : ι → ℝ) (P : Matrix ι κ ℂ) (h : (Pᴴ * diagR a * P).PosDef) :
    Fintype.card κ ≤ number a := by
  let T := P.submatrix (Subtype.val : Pos a → ι) id
  have hinj : Function.Injective T.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra e
    have he : 0 < (star v ⬝ᵥ ((Pᴴ * diagR a * P) *ᵥ v)).re := h.re_dotProduct_pos e
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec] at he
    have hf (i : ι) (hi : 0 < a i) : (P *ᵥ v) i = 0 := congrFun hv ⟨i,hi⟩
    exact (not_lt_of_ge (nonpositive a _ hf)) he
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

theorem compare {a : ι → ℝ} {b : κ → ℝ} (P : Matrix ι κ ℂ)
    (h : Pᴴ * diagR a * P = diagR b) : number b ≤ number a := by
  let f : Pos b → κ := Subtype.val
  apply dimension a (P.submatrix id f)
  have hs := restricted b
  rw [← h,submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id] at hs
  rw [conjTranspose_submatrix]
  exact hs

end CQC.Cover.Pencil
