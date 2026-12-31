import CQC.SignalDiscard

/-! Simultaneous reflection of the unobserved qubit coordinates
acts by transposition when Bob's two preparation rays are real.
Entropy is invariant, including at a degenerate spectrum. -/
noncomputable section
namespace CQC.Signals
open Matrix CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem diagonal_flip (d : ι → ℝ) : (diagR d)ᵀ = diagR d := by
  simp [diagR]

noncomputable def reflected (U : Frame ι) : Frame ι := by
  let V := (star (U : Mat ι))ᵀ
  have h : star V = (U : Mat ι)ᵀ := by
    ext i j : 1
    simp [V,star_eq_conjTranspose]
  refine ⟨V,Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [h]
  change (U : Mat ι)ᵀ * (star (U : Mat ι))ᵀ = 1
  rw [← Matrix.transpose_mul,isometry,transpose_one]

theorem reflect_resolution {M : Mat ι} {U : Frame ι} {d : ι → ℝ} (h : Resolves M U d) :
    Resolves Mᵀ (reflected U) d := by
  have e : star ((reflected U) : Mat ι) = (U : Mat ι)ᵀ := by
    change star ((star (U : Mat ι))ᵀ) = _
    ext i j : 1
    simp [star_eq_conjTranspose]
  rw [Resolves,e]
  change (U : Mat ι)ᵀ * Mᵀ * (star (U : Mat ι))ᵀ = _
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,← Matrix.mul_assoc,
    show star (U : Mat ι) * M * (U : Mat ι) = _ from h,diagonal_flip]

theorem transpose_entropy {M : Mat ι} (h : M.IsHermitian) :
    vonNeumann Mᵀ = vonNeumann M := by
  rw [entropy_eq ((isHermitian_transpose_iff _).mpr h)
    (reflect_resolution (canonical h)),entropy_eq h (canonical h)]

theorem transpose_left (M : Mat AB) : redA Mᵀ = (redA M)ᵀ := by
  ext i j : 1
  simp [redA,Matrix.sum_apply]

theorem transpose_right (M : Mat AB) : redB Mᵀ = (redB M)ᵀ := by
  ext i j : 1
  simp [redB,Matrix.sum_apply]

theorem transpose_quantum {M : Mat AB} (h : M.IsHermitian) :
    quantum Mᵀ = quantum M := by
  have a : (redA M).IsHermitian := by
    rw [redA,Fin.sum_univ_three]
    exact ((h.submatrix _).add (h.submatrix _)).add (h.submatrix _)
  have b : (redB M).IsHermitian := by
    rw [redB,Fin.sum_univ_two]
    exact (h.submatrix _).add (h.submatrix _)
  rw [quantum,quantum,transpose_left,transpose_right,
    transpose_entropy a,transpose_entropy b,transpose_entropy h]

end CQC.Signals
#print axioms CQC.Signals.reflect_resolution
#print axioms CQC.Signals.transpose_entropy
#print axioms CQC.Signals.transpose_quantum
