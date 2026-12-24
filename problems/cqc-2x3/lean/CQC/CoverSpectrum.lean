import CQC.CoverBoundary
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Entropy of an actual complex matrix. Two spectral resolutions can
differ at repeated eigenvalues. The intertwining matrix proves that
every spectral sum agrees. Mixing with a scalar matrix then gives a
continuous entropy curve without choosing ordered eigenvalues. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev Frame (ι : Type*) [DecidableEq ι] [Fintype ι] := Matrix.unitaryGroup ι ℂ

def diagR (l : ι → ℝ) : Mat ι := diagonal (fun i => (l i : ℂ))

def Resolves (M : Mat ι) (U : Frame ι) (l : ι → ℝ) : Prop :=
  star (U : Mat ι) * M * (U : Mat ι) = diagR l

theorem isometry (U : Frame ι) : star (U : Mat ι) * (U : Mat ι) = 1 :=
  unitary.star_mul_self_of_mem U.property

theorem onto (U : Frame ι) : (U : Mat ι) * star (U : Mat ι) = 1 :=
  unitary.mul_star_self_of_mem U.property

theorem canonical {M : Mat ι} (hM : M.IsHermitian) :
    Resolves M hM.eigenvectorUnitary hM.eigenvalues :=
  hM.star_mul_self_mul_eq_diagonal

theorem transform {M : Mat ι} {U V : Frame ι} {l k : ι → ℝ}
    (hl : Resolves M U l) (hk : Resolves M V k) (f : ℝ → ℝ) :
    diagR (f ∘ l) * (star (U : Mat ι) * (V : Mat ι)) =
    (star (U : Mat ι) * (V : Mat ι)) * diagR (f ∘ k) := by
  let T := star (U : Mat ι) * (V : Mat ι)
  have a : diagR l * T = T * diagR k := by
    unfold Resolves at hl hk
    dsimp [T]
    rw [← hl, ← hk]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat ι), onto U, one_mul,
        ← Matrix.mul_assoc (V : Mat ι), onto V, one_mul]
  change diagR _ * T = T * diagR _
  ext i j : 1
  have b := congrArg (fun A : Mat ι => A i j) a
  simp only [diagR, diagonal_mul, mul_diagonal, Function.comp_apply] at b ⊢
  by_cases h : T i j = 0
  · rw [h, mul_zero, zero_mul]
  · rw [mul_comm (T i j)] at b
    rw [Complex.ofReal_injective (mul_right_cancel₀ h b), mul_comm]

theorem spectral_sum {M : Mat ι} {U V : Frame ι} {l k : ι → ℝ}
    (hl : Resolves M U l) (hk : Resolves M V k) (f : ℝ → ℝ) :
    ∑ i, f (l i) = ∑ i, f (k i) := by
  let T := star (U : Mat ι) * (V : Mat ι)
  let S := star (V : Mat ι) * (U : Mat ι)
  have inv (A B : Frame ι) :
      star (A : Mat ι) * (B : Mat ι) * (star (B : Mat ι) * (A : Mat ι)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B : Mat ι), onto, one_mul, isometry]
  have e : trace (diagR (f ∘ l)) = trace (diagR (f ∘ k)) := by
    calc
      _ = trace (diagR (f ∘ l) * (T * S)) := by rw [show T*S = 1 from inv U V, mul_one]
      _ = trace (T * diagR (f ∘ k) * S) := by
        rw [← Matrix.mul_assoc, show diagR (f ∘ l) * T = _ from transform hl hk f]
      _ = _ := by rw [trace_mul_cycle, show S*T = 1 from inv V U, one_mul]
  apply Complex.ofReal_injective
  simpa only [diagR, trace_diagonal, Function.comp_apply, Complex.ofReal_sum] using e

open Classical in
def vonNeumann (M : Mat ι) : ℝ :=
  if h : M.IsHermitian then bits h.eigenvalues else 0

theorem entropy_eq {M : Mat ι} (h : M.IsHermitian) {U : Frame ι} {l : ι → ℝ}
    (hl : Resolves M U l) : vonNeumann M = bits l := by
  rw [vonNeumann, dif_pos h]
  unfold bits entropy
  rw [spectral_sum (canonical h) hl (fun x => x * Real.log x)]

def mix (M : Mat ι) (d t : ℝ) : Mat ι := (1 - t) • M + (t*d) • (1 : Mat ι)

omit [Fintype ι] in
theorem mix_zero (M : Mat ι) (d : ℝ) : mix M d 0 = M := by simp [mix]

omit [Fintype ι] in
theorem mix_hermitian {M : Mat ι} (h : M.IsHermitian) (d t : ℝ) :
    (mix M d t).IsHermitian := by
  unfold IsHermitian mix
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h.eq]
  simp

theorem mix_resolves {M : Mat ι} {U : Frame ι} {l : ι → ℝ}
    (h : Resolves M U l) (d t : ℝ) :
    Resolves (mix M d t) U (fun i => (1-t)*l i + t*d) := by
  unfold Resolves at *
  rw [mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, h, Matrix.mul_one, isometry]
  ext i j : 1
  simp only [diagR, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply]
  split <;> simp [Complex.real_smul]

theorem entropy_curve {M : Mat ι} (h : M.IsHermitian) (d : ℝ) :
    Continuous (fun t : ℝ => vonNeumann (mix M d t)) := by
  have he : (fun t : ℝ => vonNeumann (mix M d t)) =
      (fun t => bits (fun i => (1-t)*h.eigenvalues i + t*d)) :=
    funext fun t => entropy_eq (mix_hermitian h d t) (mix_resolves (canonical h) d t)
  rw [he]
  exact Boundary.bits_continuous.comp (show Continuous (fun t : ℝ =>
    fun i => (1-t)*h.eigenvalues i + t*d) by fun_prop)

theorem mix_definite {M : Mat ι} (h : M.PosSemidef) {d t : ℝ} (hd : 0 < d)
    (ht : 0 < t) (h1 : t ≤ 1) : (mix M d t).PosDef := by
  refine ⟨mix_hermitian h.1 d t, fun v hv => ?_⟩
  rw [mix, add_mulVec, dotProduct_add, smul_mulVec_assoc, smul_mulVec_assoc,
    dotProduct_smul, dotProduct_smul, one_mulVec, Complex.real_smul, Complex.real_smul]
  have a : 0 ≤ ((1-t : ℝ) : ℂ) := by
    simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
      Complex.ofReal_im, and_true]
    exact sub_nonneg.mpr h1
  have b : 0 < ((t*d : ℝ) : ℂ) := by
    simp only [Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
      Complex.ofReal_im, and_true]
    exact mul_pos ht hd
  exact add_pos_of_nonneg_of_pos (mul_nonneg a (h.2 v))
    (mul_pos b (dotProduct_star_self_pos_iff.mpr hv))

end CQC.Cover.Physical
