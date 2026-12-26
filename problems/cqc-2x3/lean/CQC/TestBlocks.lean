import CQC.TestProfile
import CQC.TestDeterminant
import CQC.CoverSlices

/-! Compression into orthogonal blocks is contractive for each
binary test. The blocks may have any common finite dimension. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder InnerProductSpace

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

theorem plus_readout [Nonempty ι] (Q : Frame ι) {X : Mat ι} (hx : X.IsHermitian) :
    tracePlus (observed Q X) ≤ tracePlus (spectrum X) := by
  let U := hx.eigenvectorUnitary
  let d := spectrum X
  let b := fun i => max (d i) 0
  have ho : born (frameONB Q) (frameONB U) d = observed Q X :=
    born_observed (resolves_spec hx) Q
  rw [← ho]
  refine le_trans (b := ∑ i, born (frameONB Q) (frameONB U) b i) ?_ ?_
  · refine sum_le_sum fun i _ => max_le ?_ ?_
    · exact sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    exact born_nonneg _ _ (fun _ => le_max_right _ _) _
  exact le_of_eq (born_sum (frameONB Q) (frameONB U).orthonormal b)

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem slab_star (e : J × K ≃ ι) (D : Frame ι) {M : Mat ι} (h : M.IsHermitian) (j : J) :
    (slab e D M j).IsHermitian := by
  have hc : (coordinates D M).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul _ h
  unfold slab IsHermitian
  rw [conjTranspose_submatrix,hc.eq]

omit [Fintype J] [DecidableEq J] in
theorem slab_pd (e : J × K ≃ ι) (D : Frame ι) {M : Mat ι} (h : M.PosDef) (j : J) :
    (slab e D M j).PosDef := by
  let T : Matrix ι K ℂ := (1 : Mat ι).submatrix id (fun k => e (j,k))
  have hD : Function.Injective (D : Mat ι).mulVec :=
    injective_from_normalization (M := 1) (by rw [Matrix.mul_one,isometry])
  have hp : (coordinates D M).PosDef := h.conjTranspose_mul_mul_same hD
  have ht : Function.Injective T.mulVec := by
    intro x y he
    funext k
    have hk := congrFun he (e (j,k))
    simpa [T,Matrix.mulVec,dotProduct,Matrix.one_apply] using hk
  have he : Tᴴ * coordinates D M * T = slab e D M j := by
    ext i k : 1
    simp [slab,T,Matrix.mul_apply,Matrix.one_apply]
  rw [← he]
  exact hp.conjTranspose_mul_mul_same ht

theorem plus_blocks [Nonempty ι] (e : J × K ≃ ι) (D : Frame ι) {M : Mat ι}
    (hm : M.IsHermitian) :
    (∑ j, tracePlus (spectrum (slab e D M j))) ≤ tracePlus (spectrum M) := by
  let V := fun j => (slab_star e D hm j).eigenvectorUnitary
  let W := refinedFrame e D V
  have he (j : J) (k : K) : observed W M (e (j,k)) = spectrum (slab e D M j) k := by
    have h : slab e W M j = diagR (spectrum (slab e D M j)) :=
      (refined_block e D V M j).trans (resolves_spec (slab_star e D hm j))
    change (slab e W M j k k).re = _
    rw [h,diagR,diagonal_apply_eq,Complex.ofReal_re]
  have q := plus_readout W hm
  rw [tracePlus,← e.sum_comp,Fintype.sum_prod_type] at q
  simp_rw [he] at q
  exact q

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem slab_add (e : J × K ≃ ι) (D : Frame ι) (M N : Mat ι) (j : J) :
    slab e D (M+N) j = slab e D M j + slab e D N j := by
  simp only [slab,coordinates,Matrix.mul_add,Matrix.add_mul]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem slab_neg (e : J × K ≃ ι) (D : Frame ι) (M : Mat ι) (j : J) :
    slab e D (-M) j = -slab e D M j := by
  simp only [slab,coordinates,Matrix.mul_neg,Matrix.neg_mul]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem slab_pencil (e : J × K ≃ ι) (D : Frame ι) (C L : Mat ι) (t : ℝ) (j : J) :
    slab e D (L-t • C) j = slab e D L j-t • slab e D C j := by
  simp only [slab,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem block_tests [Nonempty ι] (e : J × K ≃ ι) (D : Frame ι) {C L : Mat ι}
    (hc : C.IsHermitian) (hl : L.IsHermitian) (t : ℝ) :
    (∑ j, test (slab e D C j) (slab e D L j) t) ≤ test C L t := by
  have h := plus_blocks e D (pencil_hermitian hc hl t)
  have g := plus_blocks e D (pencil_hermitian hc hl.neg t)
  simp_rw [slab_pencil] at h g
  simp_rw [slab_neg] at g
  simp only [test,sum_add_distrib]
  exact add_le_add h g

theorem block_sample [Nonempty ι] (e : J × K ≃ ι) (D : Frame ι) {C L : Mat ι}
    (hc : C.IsHermitian) (hl : L.IsHermitian) (n : ℕ) :
    (∑ j, sumTests (slab e D C j) (slab e D L j) n) ≤ sumTests C L n := by
  unfold sumTests
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum,← sum_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (block_tests e D hc hl _) (mesh_pos n k).le) (weight_nonneg hk)

end CQC.Testing
