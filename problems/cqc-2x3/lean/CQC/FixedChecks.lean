import CQC.SmallRegion
import CQC.EdgeCap

/-! Common interface after the two endpoint reductions. The only
remaining tests here concern the qutrit trace polynomials of the small
square and cap, and the estimates for the comparison rectangles. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Cover.Geometry CQC.Entropy
open scoped Matrix ComplexOrder

def BoxBounds : Prop :=
  ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 →
      Regional (1/400000000) x z) t

theorem from_checks (small : SmallChecks) (cap : CapTests) (boxes : BoxBounds) :
    ThreeEstimates := ⟨square_input small,cap.region,boxes⟩

theorem all_from_checks (small : SmallChecks) (cap : CapTests) (boxes : BoxBounds)
    {Q R : Setting} {M : Mat AB} (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_three (from_checks small cap boxes) hp hs

end CQC.Cover.Application
