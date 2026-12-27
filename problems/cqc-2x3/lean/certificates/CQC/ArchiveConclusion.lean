import CQC.FrameProved
import CQC.SupportRegions

/-! The remaining archive obligations in the literal all-rank
statement. The entries and discrete tests are fully specified by
the imported modules. The three inputs below are explicit. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem classified_from_tests (atoms : AtomTests) (matrices : MatrixTests) (disks : DiskTests)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_rectangle_inputs atoms (from_two matrices disks) hp hs

theorem relative_from_tests (atoms : AtomTests) (matrices : MatrixTests) (disks : DiskTests)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_rectangle_inputs atoms (from_two matrices disks) hp hs

end CQC.Cover.Application

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Application CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

variable {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
  {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
  {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}

theorem from_tests (atoms : AtomTests) (matrices : MatrixTests) (disks : DiskTests)
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (h : M.PosSemidef) (ht : Matrix.trace M = 1) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd h) + spectral (redB_psd h) - spectral h :=
  from_rectangle_inputs atoms (from_two matrices disks) ha hb h ht

end CQC.Cover.Support
#print axioms CQC.Cover.Application.classified_from_tests
#print axioms CQC.Cover.Application.relative_from_tests
#print axioms CQC.Cover.Support.from_tests
