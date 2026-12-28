import CQC.RectProved
import CQC.ClosedAxis
import CQC.VerifiedU01
import CQC.ExplicitBits

/-! All ranks on the closed rectangle of the first unrestricted entry.
No predicate about the certificates remains among the hypotheses. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.U01
open CQC.Cover.Application CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem classified (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 1/100) (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  regional verified_atoms hp hs hx hz

theorem lower_bound (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 1/100) (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  Entry.quantitative_closed verified_atoms verified hp hs (coordinates hx hz)

theorem relative_bound (hp : paired Q R) (hs : State M)
    (hx : smallMean Q R M ≤ 1/100) (hz : largeMean Q R M ∈ Set.Icc (59/160) (3/8)) :
    (regionalRate (1/400000000) Q R M / (1+regionalRate (1/400000000) Q R M)) *
      quantum M ≤ defect Q R M :=
  Entry.relative verified_atoms verified hp hs (coordinates hx hz)

end CQC.Cover.Boxes.Recorded.U01

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem first_rectangle
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hx : smallMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ≤ 1/100)
    (hz : largeMean ⟨QA,QB⟩ ⟨RA,RB⟩ M ∈ Set.Icc (59/160) (3/8)) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  support_bound hm (U01.classified (paired_frames ha hb) ⟨hm,ht⟩ hx hz).1

end CQC.Cover.Support
