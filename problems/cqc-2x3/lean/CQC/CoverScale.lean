import CQC.CoverIndex

/-! Diagonal scaling of a positive pencil in one fixed spectral basis. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

def shifted (C : Mat ι) (s : ℝ) := C + s • (1 : Mat ι)

omit [Fintype ι] in
theorem shifted_herm (hc : C.IsHermitian) (s : ℝ) : (shifted C s).IsHermitian := by
  unfold shifted IsHermitian
  rw [conjTranspose_add,conjTranspose_smul,conjTranspose_one,star_trivial,hc.eq]

theorem shifted_pd (hc : C.PosDef) {s : ℝ} (hs : 0 ≤ s) : (shifted C s).PosDef := by
  refine ⟨shifted_herm hc.1 s,fun v hv => ?_⟩
  rw [shifted,add_mulVec,dotProduct_add,smul_mulVec_assoc,one_mulVec,dotProduct_smul,
    Complex.real_smul]
  exact add_pos_of_pos_of_nonneg (hc.2 v hv)
    (mul_nonneg (Complex.le_def.mpr ⟨hs,rfl⟩) (dotProduct_star_self_pos_iff.mpr hv).le)

theorem shift_spectrum {l : ι → ℝ} {U : Frame ι}
    (hu : Resolves C U l) (s : ℝ) :
    Resolves (shifted C s) U (fun i => l i + s) := by
  simpa [sub_eq_add_neg,shifted] using shift_resolves hu (-s)

omit [Fintype ι] in
theorem diag_herm (a : ι → ℝ) : (diagR a).IsHermitian := by
  ext i j : 1
  by_cases h : i = j
  · subst j; simp [diagR]
  simp [diagR,diagonal_apply,h,Ne.symm h]

theorem diag_mul (a b : ι → ℝ) : diagR a * diagR b = diagR (fun i => a i*b i) := by
  simp only [diagR,diagonal_mul_diagonal,Complex.ofReal_mul]

omit [Fintype ι] in
theorem diag_one (a : ι → ℝ) (h : ∀ i, a i = 1) : diagR a = 1 := by
  ext i j : 1
  simp only [diagR,diagonal_apply,h,Complex.ofReal_one,one_apply]

def normal (hc : C.PosDef) (s : ℝ) : Mat ι :=
  (hc.1.eigenvectorUnitary : Mat ι) *
    diagR (fun i => (Real.sqrt (hc.1.eigenvalues i + s))⁻¹)

theorem normal_inverse (hc : C.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    ∃ T : Mat ι, normal hc s * T = 1 := by
  let U := hc.1.eigenvectorUnitary
  let d (i : ι) := Real.sqrt (hc.1.eigenvalues i + s)
  refine ⟨diagR d * star (U : Mat ι),?_⟩
  rw [normal,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (diagR d),diag_mul]
  have e (i : ι) : (Real.sqrt (hc.1.eigenvalues i + s))⁻¹ * d i = 1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hc.eigenvalues_pos i) hs)).ne'
  rw [diag_one _ e,Matrix.mul_one]
  exact onto U

theorem normalize (hc : C.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    (normal hc s)ᴴ * shifted C s * normal hc s = 1 := by
  have e := shift_spectrum (canonical hc.1) s
  unfold Resolves at e
  rw [star_eq_conjTranspose] at e
  rw [normal,conjTranspose_mul,(diag_herm _).eq]
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← Matrix.mul_assoc (shifted C s),← Matrix.mul_assoc (hc.1.eigenvectorUnitary : Mat ι)ᴴ,
    e,diag_mul,diag_mul]
  apply diag_one
  intro i
  have hp := add_pos_of_pos_of_nonneg (hc.eigenvalues_pos i) hs
  have ht := Real.sqrt_pos.mpr hp
  field_simp

end CQC.Cover.Pencil
