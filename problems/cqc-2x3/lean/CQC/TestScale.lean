import CQC.TestInertia

/-! Transfer of threshold counts to a normalized Hermitian matrix. The
normalization is diagonal in a spectral basis of the reference. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (M : Mat ι) (r : ℝ) := M + r • (1 : Mat ι)

theorem shifted {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d) (r : ℝ) :
    Resolves (shift M r) U (fun i => d i + r) := by
  unfold Resolves at *
  rw [shift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,h,Matrix.mul_one,
    isometry]
  ext i j : 1
  simp only [diagR,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,diagonal_apply]
  split <;> simp [Complex.real_smul]

theorem neg_resolves {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d) :
    Resolves (-M) U (fun i => -d i) := by
  unfold Resolves at *
  rw [Matrix.mul_neg, Matrix.neg_mul,h]
  ext i j : 1
  by_cases he : i = j <;> simp [diagR,diagonal_apply,he]

theorem count_congruent {M N T S : Mat ι} {U V : Frame ι} {d e : ι → ℝ}
    (hU : Resolves M U d) (hV : Resolves N V e) (h : star T * M * T = N) (ht : T*S = 1) :
    count d = count e := by
  have he : (U : Mat ι) * diagR d * star (U : Mat ι) = M := by
    change coordinates U M = diagR d at hU
    rw [← hU]
    exact inFrame_coordinates U M
  apply inertia (star (U : Mat ι) * T * (V : Mat ι)) (star (V : Mat ι) * S * (U : Mat ι))
  · rw [← star_eq_conjTranspose,Matrix.star_mul,Matrix.star_mul,star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagR d),← Matrix.mul_assoc (U : Mat ι),← Matrix.mul_assoc
      (U : Mat ι),he]
    rw [← Matrix.mul_assoc (star T), ← Matrix.mul_assoc (star T * M),h]
    rw [← Matrix.mul_assoc]
    exact hV
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V : Mat ι),onto,one_mul,← Matrix.mul_assoc T,
    ht,one_mul,isometry]

def invRoot (d : ι → ℝ) (s : ℝ) := diagR (fun i => (Real.sqrt (d i+s))⁻¹)

def scale (U : Frame ι) (d : ι → ℝ) (s : ℝ) := (U : Mat ι) * invRoot d s

def scaled (U : Frame ι) (d : ι → ℝ) (L : Mat ι) (s : ℝ) :=
  star (scale U d s) * L * scale U d s

omit [Fintype ι] in
theorem invRoot_star (d : ι → ℝ) (s : ℝ) : star (invRoot d s) = invRoot d s := by
  ext i j : 1
  by_cases e : i = j
  · subst j; simp [invRoot,diagR,star_eq_conjTranspose]
  simp [invRoot,diagR,star_eq_conjTranspose,diagonal_apply,e,Ne.symm e]

theorem scaled_eq (U : Frame ι) (d : ι → ℝ) (L : Mat ι) (s : ℝ) :
    scaled U d L s = invRoot d s * coordinates U L * invRoot d s := by
  rw [scaled,scale,Matrix.star_mul,invRoot_star,coordinates]
  simp only [Matrix.mul_assoc]

theorem scale_inv (U : Frame ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s) :
    scale U d s * (diagR (fun i => Real.sqrt (d i+s)) * star (U : Mat ι)) = 1 := by
  have hr (i : ι) : (Real.sqrt (d i+s) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hd i) hs)).ne'
  have hh : invRoot d s * diagR (fun i => Real.sqrt (d i+s)) = 1 := by
    simp [invRoot,diagR,diagonal_mul_diagonal,hr,inv_mul_cancel₀,diagonal_one]
  rw [scale,← Matrix.mul_assoc,Matrix.mul_assoc (U : Mat ι),hh,Matrix.mul_one,onto]

theorem normalize {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves M U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s) :
    scaled U d (shift M s) s = 1 := by
  have e : coordinates U (shift M s) = diagR (fun i => d i+s) := shifted h s
  rw [scaled_eq,e,invRoot,diagR,diagR,diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext i j : 1
  rw [diagonal_apply,Matrix.one_apply]
  split
  · have hp := add_pos_of_pos_of_nonneg (hd i) hs
    have hr := Real.sqrt_pos.mpr hp
    have hr' : (Real.sqrt (d i+s) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hx : ((d i+s : ℝ) : ℂ) = (Real.sqrt (d i+s) : ℂ)^2 := by
      exact_mod_cast (Real.sq_sqrt hp.le).symm
    rw [Complex.ofReal_inv,hx]
    field_simp
    ring
  rfl

theorem scale_count {C L : Mat ι} {U V W : Frame ι} {d e r : ι → ℝ}
    (h : Resolves C U d) (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 0 ≤ s) (t : ℝ)
    (hV : Resolves (L-t • C) V e) (hW : Resolves (scaled U d L s) W r) :
    count (fun i => e i + -(t*s)) = count (fun i => r i + -t) := by
  apply count_congruent (shifted hV (-(t*s))) (shifted hW (-t)) _ (scale_inv U hd hs)
  have e1 : shift (L-t • C) (-(t*s)) = L - t • shift C s := by
    rw [shift,shift,smul_add,smul_smul,neg_smul,sub_eq_add_neg,sub_eq_add_neg,neg_add,add_assoc]
  rw [e1,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    show star (scale U d s) * shift C s * scale U d s = 1 from normalize h hd hs]
  rw [shift,neg_smul,← sub_eq_add_neg]
  rfl

end CQC.Testing
