import CQC.RestoredApplication
import CQC.ReachPhysical
import CQC.Projected

/-! The geometry, area calculation and numerical proof refer to exactly
the same list, including its order. No table hypothesis is left here. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Reach
open CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem addresses : ids = RestoredRows.ids := rfl

theorem area_addresses : Projected.ids = RestoredRows.ids := rfl

theorem confirmed : ∀ i ∈ ids, row i = true := RestoredRows.checked

theorem result {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M)
    (h : included (smallMean Q R M) (largeMean Q R M)) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤ quantum M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  classification confirmed hp hs h

end CQC.Cover.Boxes.Recorded.Concrete.Reach

namespace CQC.Cover.Support
open CQC.Cover.Physical CQC.Cover.Boxes.Recorded
open scoped Matrix ComplexOrder

theorem from_checked_purity
    {QA RA : Matrix.unitaryGroup (Fin 2) ℂ}
    {QB RB : Matrix.unitaryGroup (Fin 3) ℂ}
    {M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (ha : ∀ i j, Complex.normSq ((star (QA : Mat Physical.A) * (RA : Mat Physical.A)) i j) = 1/2)
    (hb : ∀ i j, Complex.normSq ((star (QB : Mat Physical.B) * (RB : Mat Physical.B)) i j) = 1/3)
    (hm : M.PosSemidef) (ht : Matrix.trace M = 1)
    (hq : (Matrix.trace (redA M * redA M)).re ≤ 1/2 + (22641509/100000000:ℝ)^2) :
    measured (bornTable ⟨QA,QB⟩ M) + measured (bornTable ⟨RA,RB⟩ M) ≤
      spectral (redA_psd hm) + spectral (redB_psd hm) - spectral hm :=
  from_purity (QA := QA) (RA := RA) (QB := QB) (RB := RB)
    Concrete.Reach.confirmed ha hb hm ht hq

end CQC.Cover.Support
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.addresses
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.area_addresses
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.confirmed
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Reach.result
#print axioms CQC.Cover.Support.from_checked_purity
