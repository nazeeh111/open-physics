import CQC.TestBlocks
import CQC.TestFrenkel

/-! Data processing for the remainder after subtracting the exact
Fisher term. The channel here keeps the within-block states. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset Filter Topology CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem block_loss (e : J × K ≃ ι) (D : Frame ι) {C L : Mat ι}
    {U : Frame ι} {d : ι → ℝ} {W : J → Frame K} {a : J → K → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d)
    (hw : ∀ j, Resolves (slab e D C j) (W j) (a j)) :
    (∑ j, loss (slab e D C j) (slab e D L j) (W j) (a j)) ≤ loss C L U d := by
  have he (j : J) (_ : j ∈ univ) : Tendsto
      (sumTests (slab e D C j) (slab e D L j)) atTop
      (𝓝 (loss (slab e D C j) (slab e D L j) (W j) (a j))) := by
    have hp' := slab_pd e D hp j
    have hm' := slab_pd e D hm j
    rw [slab_add] at hp' hm'
    rw [slab_neg] at hm'
    exact representation (slab_pd e D hc j) hp' hm' (slab_star e D hl j) (hw j)
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum univ he) (representation hc hp hm hl h)
    (block_sample e D hc.isHermitian hl)

omit [Nonempty ι] in
theorem resolves_diagonal (x : ι → ℝ) : Resolves (diagR x) 1 x := by
  change star (1 : Mat ι) * diagR x * 1 = _
  simp

omit [Fintype ι] [Nonempty ι] in
theorem diag_hermitian (x : ι → ℝ) : (diagR x).IsHermitian := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR]
  simp [diagR,diagonal_apply,h,Ne.symm h]

omit [Nonempty ι] in
theorem diag_spectrum (x : ι → ℝ) : tracePlus (spectrum (diagR x)) = tracePlus x :=
  spectral_sum (resolves_spec (diag_hermitian x)) (resolves_diagonal x) (fun a => max a 0)

def diagonalize (D : Frame ι) (X : Mat ι) := diagR (observed D X)

omit [Nonempty ι] in
theorem diagonal_pd (D : Frame ι) {X : Mat ι} (h : X.PosDef) :
    (diagonalize D X).PosDef := by
  have hi : Function.Injective (D : Mat ι).mulVec :=
    injective_from_normalization (M := 1) (by rw [Matrix.mul_one,isometry])
  have hp : (coordinates D X).PosDef := h.conjTranspose_mul_mul_same hi
  apply PosDef.diagonal
  intro i
  rw [observed_real D h.posSemidef]
  have e := hp.2 (Pi.single i 1) (fun h => (one_ne_zero : (1:ℂ) ≠ 0) (by simpa using congrFun h i))
  simpa only [mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
    one_mul,transpose_apply] using e

omit [Nonempty ι] in
theorem diagonal_add (D : Frame ι) (X Y : Mat ι) :
    diagonalize D (X+Y) = diagonalize D X + diagonalize D Y := by
  ext i j : 1
  by_cases h : i = j <;>
    simp [diagonalize,diagR,diagonal_apply,observed,coordinates,Matrix.mul_add,Matrix.add_mul,h]

omit [Nonempty ι] in
theorem diagonal_neg (D : Frame ι) (X : Mat ι) :
    diagonalize D (-X) = -diagonalize D X := by
  ext i j : 1
  by_cases h : i = j <;> simp [diagonalize,diagR,diagonal_apply,observed,coordinates,h]

omit [Nonempty ι] in
theorem diagonal_pencil (D : Frame ι) (C L : Mat ι) (t : ℝ) :
    diagonalize D (L-t • C) = diagonalize D L - t • diagonalize D C := by
  ext i j : 1
  by_cases h : i = j <;>
    simp [diagonalize,diagR,diagonal_apply,observed,coordinates,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Complex.real_smul,h]

theorem measured_tests (D : Frame ι) {C L : Mat ι} (hc : C.IsHermitian) (hl : L.IsHermitian)
    (t : ℝ) : test (diagonalize D C) (diagonalize D L) t ≤ test C L t := by
  rw [test,test,← diagonal_pencil,← diagonal_neg,← diagonal_pencil,diagonalize,diagonalize,
    diag_spectrum,diag_spectrum]
  exact add_le_add (plus_readout D (pencil_hermitian hc hl t))
    (plus_readout D (pencil_hermitian hc hl.neg t))

theorem measured_loss (D : Frame ι) {C L : Mat ι} {U : Frame ι} {d : ι → ℝ}
    (hc : C.PosDef) (hp : (C+L).PosDef) (hm : (C+ -L).PosDef)
    (hl : L.IsHermitian) (h : Resolves C U d) :
    loss (diagonalize D C) (diagonalize D L) 1 (observed D C) ≤ loss C L U d := by
  have h1 := diagonal_pd D hp
  have h2 := diagonal_pd D hm
  rw [diagonal_add] at h1 h2
  rw [diagonal_neg] at h2
  exact comparison hc hp hm hl h (diagonal_pd D hc) h1 h2 (diag_hermitian _)
    (resolves_diagonal _) (fun t _ => measured_tests D hc.isHermitian hl t)

end CQC.Testing
