import CQC.TiltedBases

/-! Keep the same rank-two density matrix and align the first measurement
with the label instead. The gap is now exactly zero. -/
noncomputable section
namespace CQC.Cover.Support.Tilt
open CQC.Entropy CQC.Cover.Physical CQC.Cover.Boundary Matrix
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 2000000

def alignedQ : Setting := ⟨1,1⟩
def alignedR : Setting := ⟨H,W⟩

theorem aligned_paired : paired alignedQ alignedR := by
  constructor
  · intro i j
    simpa [alignedQ,alignedR,Physical.A] using flat_two i j
  · intro i j
    simpa [alignedQ,alignedR,Physical.B] using flat_three i j

theorem aligned_table : bornTable alignedQ state = fun i j => weights (i,j) := by
  have h : tensor alignedQ = 1 := by
    change (1 : Mat Physical.A) ⊗ₖ (1 : Mat Physical.B) = 1
    rw [one_kronecker_one]
  funext i j
  simp [bornTable,h,state,diagR]

private theorem last0 : (2 : Fin 3) ≠ 0 := by decide
private theorem last1 : (2 : Fin 3) ≠ 1 := by decide
attribute [local simp] last0 last1

theorem aligned_independent (i : Physical.A) (j : Physical.B) :
    bornTable alignedR state i j = 1/6 := by
  rw [observed]
  change 2/3 * (Complex.normSq ((H : Mat Physical.A) 0 i) *
    Complex.normSq ((W : Mat Physical.B) 0 j)) +
    1/3 * (Complex.normSq ((H : Mat Physical.A) 1 i) *
    Complex.normSq ((W : Mat Physical.B) 1 j)) = 1/6
  rw [flat_two,flat_two,flat_three,flat_three]
  norm_num

theorem aligned_location :
    smallMean alignedQ alignedR state = 0 ∧ largeMean alignedQ alignedR state = 1/3 := by
  rw [smallMean,largeMean,aligned_table]
  norm_num [mean,weights,aligned_independent,Fin.sum_univ_three]

theorem aligned_label : mutualBits (bornTable alignedQ state) = quantum state := by
  rw [quantum_value,aligned_table]
  norm_num [mutualBits,information,firstMarg,secondMarg,bits,entropy,weights,table,
    Fin.sum_univ_three,Fin.sum_univ_two]
  ring

theorem aligned_equality :
    measured (bornTable alignedQ state) + measured (bornTable alignedR state) =
      spectral (redA_psd normalized.1) + spectral (redB_psd normalized.1) -
        spectral normalized.1 := by
  rw [spectral_eq,spectral_eq,spectral_eq,measured_eq (born_nonnegative _ normalized.1),
    measured_eq (born_nonnegative _ normalized.1),aligned_label,erased aligned_paired.2,add_zero]
  rfl

end CQC.Cover.Support.Tilt
#print axioms CQC.Cover.Support.Tilt.aligned_paired
#print axioms CQC.Cover.Support.Tilt.aligned_table
#print axioms CQC.Cover.Support.Tilt.aligned_independent
#print axioms CQC.Cover.Support.Tilt.aligned_location
#print axioms CQC.Cover.Support.Tilt.aligned_label
#print axioms CQC.Cover.Support.Tilt.aligned_equality
