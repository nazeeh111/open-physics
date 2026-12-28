import CQC.RectProved
import CQC.ClosedAxis
import CQC.SupportRegions
import CQC.ArchiveTable

/-! One proposition about the two explicit finite tables is left in the
hypotheses. The conclusion quantifies over every admissible pair of
measurements and every density matrix, including singular matrices. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem classified_at_row (i : Concrete.Address) (h : Concrete.row i = true)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M)
    (hc : (Index.entry i).Covers Q R M) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  ⟨Entry.quantitative_closed verified_atoms (Concrete.verified i h) hp hs hc,
    Entry.classified verified_atoms (Concrete.verified i h) hp hs hc⟩

theorem classified_from_table (h : Concrete.passed = true)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_rectangle_inputs verified_atoms (Concrete.tiles h) hp hs

theorem relative_from_table (h : Concrete.passed = true)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_rectangle_inputs verified_atoms (Concrete.tiles h) hp hs

end CQC.Cover.Application

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem from_table (h : Concrete.passed = true)
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_rectangle_inputs verified_atoms (Concrete.tiles h) ha hb hm ht

end CQC.Cover.Support
