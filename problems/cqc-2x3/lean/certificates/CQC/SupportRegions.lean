import CQC.ExplicitBits
import CQC.SpecialRegions

/-! Statements in terms of four unitary bases, with information evaluated only
on positive cells and eigenvalues. Both closed regions include singular states. -/
noncomputable section
namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Application
open scoped Matrix ComplexOrder

variable {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
  {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
  {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}

theorem closed_regions
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (h : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M = 0 ∨
      largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ≤ 1/5 ∨
      1999/2000 ≤ largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h := by
  have hp := paired_frames ha hb
  have hs : State M := ⟨h,ht⟩
  apply support_bound h
  rcases region with hz|hz|hz
  · exact fair_information hp.1 hs hz
  · exact small_information hp hs hz
  · exact cap_information hp hs hz

theorem from_rectangle_inputs (atoms : AtomTests) (tiles : TileConditions)
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (h : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h :=
  support_bound h
    (cqc_bits_from_rectangle_inputs atoms tiles (paired_frames ha hb) ⟨h,ht⟩)

end CQC.Cover.Support

#print axioms CQC.Cover.Support.closed_regions
#print axioms CQC.Cover.Support.from_rectangle_inputs
