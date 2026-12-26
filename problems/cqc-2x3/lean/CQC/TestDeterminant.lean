import CQC.TestScale

/-! Strict spectral bounds and the determinant identity for a single
sign of a binary label. Scalar logarithms will be taken only after
these bounds have been established. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem injective_from_normalization {T M : Mat ι} (h : star T * M * T = 1) :
    Function.Injective T.mulVec := by
  have a (x : ι → ℂ) : (star T * M) *ᵥ (T *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,h,one_mulVec]
  exact Function.LeftInverse.injective (g := (star T * M).mulVec) a

theorem strict_spectrum {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hm : M.PosDef) (h : Resolves M U d) (i : ι) : 0 < d i := by
  have hi : Function.Injective (U : Mat ι).mulVec :=
    injective_from_normalization (M := 1) (by rw [Matrix.mul_one,isometry])
  have hp : (diagR d).PosDef := by
    rw [← h]
    exact hm.conjTranspose_mul_mul_same hi
  have he : 0 < (d i : ℂ) := posDef_diagonal_iff.mp hp i
  exact_mod_cast he

theorem shift_pd {M : Mat ι} (h : M.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    (shift M s).PosDef := by
  apply h.add_posSemidef
  refine ⟨?_,?_⟩
  · unfold IsHermitian
    simp
  intro x
  rw [smul_mulVec_assoc,dotProduct_smul,one_mulVec,Complex.real_smul]
  exact mul_nonneg (by exact_mod_cast hs) (dotProduct_star_self_nonneg _)

theorem det_spectral {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d) :
    M.det = ((∏ i, d i : ℝ) : ℂ) := by
  have a : (star (U : Mat ι)).det * (U : Mat ι).det = 1 := by
    rw [← det_mul,isometry,det_one]
  have e := congrArg Matrix.det (show star (U : Mat ι) * M * (U : Mat ι) = diagR d from h)
  rw [det_mul,det_mul,diagR,det_diagonal,← Complex.ofReal_prod] at e
  rw [← e,mul_right_comm,a,one_mul]

theorem det_ratio {M N P T : Mat ι} (h : star T*M*T = 1)
    (e : star T*N*T = P) : N.det = M.det*P.det := by
  have a : (star T).det * M.det * T.det = 1 := by rw [← det_mul,← det_mul,h,det_one]
  rw [← e,det_mul,det_mul]
  calc
    _ = N.det*((star T).det*M.det*T.det) := by rw [a,mul_one]
    _ = _ := by ring

theorem shifted_label {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s) :
    scaled U d (shift (C+L) s) s = shift (scaled U d L s) 1 := by
  have a : shift (C+L) s = L + shift C s := by rw [shift,shift,add_comm C,add_assoc]
  rw [a]
  conv_rhs => rw [shift,one_smul]
  unfold scaled
  rw [Matrix.mul_add,Matrix.add_mul,
    show star (scale U d s) * shift C s * scale U d s = 1 from normalize h hd hs]

theorem label_pd {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s) (hl : (C+L).PosDef) :
    (shift (scaled U d L s) 1).PosDef := by
  rw [← shifted_label h hd hs]
  exact (shift_pd hl hs).conjTranspose_mul_mul_same
    (injective_from_normalization (M := shift C s) (normalize h hd hs))

theorem label_product {C L : Mat ι} {U V W : Frame ι} {d e r : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s)
    (hv : Resolves (C+L) V e) (hw : Resolves (scaled U d L s) W r) :
    (∏ i, (e i+s)) = (∏ i, (d i+s)) * (∏ i, (r i+1)) := by
  have eq := det_ratio (T := scale U d s) (M := shift C s) (N := shift (C+L) s)
    (normalize h hd hs) (shifted_label h hd hs)
  rw [det_spectral (shifted hv s),det_spectral (shifted h s),det_spectral (shifted hw 1),
    ← Complex.ofReal_mul] at eq
  exact Complex.ofReal_injective eq

theorem scaled_neg (U : Frame ι) (d : ι → ℝ) (L : Mat ι) (s : ℝ) :
    scaled U d (-L) s = -scaled U d L s := by
  rw [scaled,Matrix.mul_neg,Matrix.neg_mul]; rfl

theorem scaled_open {C L : Mat ι} {U W : Frame ι} {d r : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s)
    (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hw : Resolves (scaled U d L s) W r) (i : ι) : r i ^ 2 < 1 := by
  have a := strict_spectrum (label_pd h hd hs hp) (shifted hw 1) i
  have hw' : Resolves (scaled U d (-L) s) W (fun i => -r i) := by
    rw [scaled_neg]; exact neg_resolves hw
  have b := strict_spectrum (label_pd h hd hs hm) (shifted hw' 1) i
  nlinarith only [mul_pos a b]

end CQC.Testing
