import CQC.FirstSector

/-! The Born probabilities and entropy sums in bits for all ranks,
including zero eigenvalues and empty outcome columns. -/
noncomputable section
namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder
set_option maxHeartbeats 16000000

theorem from_first_sector (rows : Concrete.Segment 1272 1352)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hx : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ≤ 4/25)
    (hz : largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc (1/4) (1/2)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) +
      1/6400000000 * (measured (bornTable ⟨QA,QB⟩ M)*measured (bornTable ⟨RA,RB⟩ M)) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm := by
  have bound := Concrete.FirstSector.product rows (paired_frames ha hb) ⟨hm,ht⟩ hx hz
  rw [measured_eq (born_nonnegative _ hm),measured_eq (born_nonnegative _ hm),
      spectral_eq,spectral_eq,spectral_eq]
  rw [defect,quantum] at bound
  linarith only [bound]

end CQC.Cover.Support
#print axioms CQC.Cover.Support.from_first_sector
