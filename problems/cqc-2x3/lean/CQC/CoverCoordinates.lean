import CQC.CoverState

/-! Coordinates of finite states in unitary frames. These lemmas identify the
spectral data used in the entropy comparisons with actual matrix entries. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinates (U : Frame ι) (M : Mat ι) : Mat ι :=
  star (U : Mat ι) * M * (U : Mat ι)

def observed (U : Frame ι) (M : Mat ι) (i : ι) := (coordinates U M i i).re

def inFrame (U : Frame ι) (M : Mat ι) : Mat ι :=
  (U : Mat ι) * M * star (U : Mat ι)

theorem coordinates_inFrame (U : Frame ι) (M : Mat ι) :
    coordinates U (inFrame U M) = M := by
  rw [coordinates, inFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    isometry, one_mul, Matrix.mul_assoc, isometry, Matrix.mul_one]

theorem inFrame_coordinates (U : Frame ι) (M : Mat ι) :
    inFrame U (coordinates U M) = M := by
  rw [coordinates, inFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    onto, one_mul, Matrix.mul_assoc, onto, Matrix.mul_one]

theorem coordinates_injective (U : Frame ι) : Function.Injective (coordinates U) :=
  Function.LeftInverse.injective (inFrame_coordinates U)

theorem coordinates_mul (U : Frame ι) (M N : Mat ι) :
    coordinates U (M*N) = coordinates U M * coordinates U N := by
  simp only [coordinates, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Mat ι), onto, one_mul]

theorem coordinates_sum {J : Type*} [Fintype J] (U : Frame ι) (M : J → Mat ι) :
    coordinates U (∑ j, M j) = ∑ j, coordinates U (M j) := by
  simp only [coordinates, Matrix.mul_sum, Matrix.sum_mul]

theorem observed_sum {J : Type*} [Fintype J] (U : Frame ι) (M : J → Mat ι) :
    observed U (∑ j, M j) = ∑ j, observed U (M j) := by
  funext i
  simp only [observed, coordinates_sum, Matrix.sum_apply, Complex.re_sum, Finset.sum_apply]

theorem coordinates_psd (U : Frame ι) {M : Mat ι} (hm : M.PosSemidef) :
    (coordinates U M).PosSemidef :=
  hm.conjTranspose_mul_mul_same _

theorem observed_nonneg (U : Frame ι) {M : Mat ι} (hm : M.PosSemidef) (i : ι) :
    0 ≤ observed U M i := by
  have h := (coordinates_psd U hm).2 (Pi.single i 1)
  simp only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
    one_mul, transpose_apply] at h
  exact (Complex.le_def.mp h).1

theorem observed_real (U : Frame ι) {M : Mat ι} (hm : M.PosSemidef) (i : ι) :
    (observed U M i : ℂ) = coordinates U M i i :=
  Complex.conj_eq_iff_re.mp ((coordinates_psd U hm).isHermitian.apply i i)

theorem observed_total (U : Frame ι) (M : Mat ι) :
    ∑ i, observed U M i = (trace M).re := by
  have h : trace (coordinates U M) = trace M := by
    rw [coordinates, trace_mul_cycle, onto, one_mul]
  rw [← h]
  simp only [observed, trace, diag_apply, Complex.re_sum]

theorem observed_spectrum {U : Frame ι} {M : Mat ι} {d : ι → ℝ}
    (h : Resolves M U d) : observed U M = d := by
  funext i
  rw [observed, show coordinates U M = _ from h, diagR, diagonal_apply_eq, Complex.ofReal_re]

theorem state_spectrum {M : Mat ι} (hm : M.PosSemidef) :
    ∃ (U : Frame ι) (d : ι → ℝ), Resolves M U d ∧ ∀ i, 0 ≤ d i :=
  ⟨_,_,canonical hm.isHermitian,hm.eigenvalues_nonneg⟩

def frameVec (U : Frame ι) (j : ι) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm (fun i => (U : Mat ι) i j)

theorem frameVec_inner (U V : Frame ι) (i j : ι) :
    ⟪frameVec U i,frameVec V j⟫_ℂ = (star (U : Mat ι) * (V : Mat ι)) i j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, star_eq_conjTranspose,
    conjTranspose_apply, Complex.star_def]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem frameVec_orthonormal (U : Frame ι) : Orthonormal ℂ (frameVec U) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [frameVec_inner, isometry, Matrix.one_apply]

variable [Nonempty ι]

def frameONB (U : Frame ι) : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
  OrthonormalBasis.mk (frameVec_orthonormal U)
    ((frameVec_orthonormal U).linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

theorem frameONB_inner (U V : Frame ι) (i j : ι) :
    ⟪frameONB U i,frameONB V j⟫_ℂ = (star (U : Mat ι) * (V : Mat ι)) i j := by
  rw [frameONB, frameONB, OrthonormalBasis.coe_mk, OrthonormalBasis.coe_mk, frameVec_inner]

theorem spectral_entry {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves M U d) (Q : Frame ι) (i j : ι) :
    ∑ k, (d k : ℂ) * (⟪frameONB Q i,frameONB U k⟫_ℂ *
      ⟪frameONB U k,frameONB Q j⟫_ℂ) = coordinates Q M i j := by
  have t : coordinates Q M = (star (Q : Mat ι) * (U : Mat ι)) * diagR d *
      (star (U : Mat ι) * (Q : Mat ι)) := by
    rw [← show coordinates U M = _ from h, coordinates]
    simp only [coordinates, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat ι), onto, one_mul,
      ← Matrix.mul_assoc (U : Mat ι), onto, one_mul]
  rw [t, Matrix.mul_apply]
  simp only [frameONB_inner,diagR, mul_diagonal]
  exact sum_congr rfl fun _ _ => by ring

theorem born_observed {M : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (h : Resolves M U d) (Q : Frame ι) :
    born (frameONB Q) (frameONB U) d = observed Q M := by
  funext i
  rw [observed, ← spectral_entry h, born]
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← inner_conj_symm (frameONB U k) (frameONB Q i), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

end CQC.Cover.Physical
