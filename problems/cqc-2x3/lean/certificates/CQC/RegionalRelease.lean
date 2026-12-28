import CQC.RectProved
import CQC.ClosedAxis
import CQC.VerifiedEleven
import CQC.ExplicitBits

/-! The sign and equality condition on two adjoining rectangles.
Every numerical comparison for this application is supplied by the imports. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Eleven
open CQC.Cover.Application CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem classified (hp : paired Q R) (hs : State M)
    (h : Region (smallMean Q R M) (largeMean Q R M)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  regional verified_atoms hp hs h

theorem lower_bound (hp : paired Q R) (hs : State M)
    (h : Region (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  by
    obtain ⟨_,hv,hc⟩ := covered h
    exact Entry.quantitative_closed verified_atoms hv hp hs hc

end CQC.Cover.Boxes.Recorded.Eleven

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem two_rectangles
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (region : Eleven.Region (smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M) (largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (Eleven.classified (paired_frames ha hb) ⟨hm,ht⟩ region).1

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Eleven.classified
#print axioms CQC.Cover.Boxes.Recorded.Eleven.lower_bound
#print axioms CQC.Cover.Support.two_rectangles
