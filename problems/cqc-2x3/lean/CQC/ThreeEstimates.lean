import CQC.PlaneRegion
import CQC.AxisConclusion

/-! The remaining analytic and finite comparisons. Their mathematical
content is exactly the first three fields of Application.Inputs. The
plane bound and the whole zero-mean classification are now theorems. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Geometry CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder

structure ThreeEstimates : Prop where
  small : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z
  cap : ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → 1999/2000 ≤ z → Regional (1/500) x z
  boxes : ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 → Regional (1/400000000) x z) t

theorem ThreeEstimates.inputs (h : ThreeEstimates) : Inputs :=
  ⟨h.small,h.cap,h.boxes,Plane.regional⟩

theorem all_from_three (h : ThreeEstimates) {Q R : Setting} {M : Mat AB}
    (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  ⟨quantitative_from_regions h.inputs hp hs,inequality_from_regions h.inputs hp hs,
    classification_from_regions h.inputs hp hs⟩

end CQC.Cover.Application
