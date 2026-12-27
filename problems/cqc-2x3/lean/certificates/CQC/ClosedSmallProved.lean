import CQC.ClosedSmall
import CQC.SquareProved

/-! The closed small square at every rank, with the full regional coefficient. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder
variable {Q R : Setting} {M : Mat AB}

theorem small_quantitative (hp : paired Q R) (hs : State M)
    (hz : largeMean Q R M ≤ 1/5) :
    1/4000 * reserve Q R M ≤ Real.log 2 * defect Q R M :=
  Upper.quantitative Weyl.small_region hp hs hz

theorem small_relative (hp : paired Q R) (hs : State M)
    (hz : largeMean Q R M ≤ 1/5) :
    (regionalRate (1/4000) Q R M / (1+regionalRate (1/4000) Q R M)) *
      quantum M ≤ defect Q R M :=
  regional_bound Q R hs (by norm_num) (small_quantitative hp hs hz)

theorem small_information (hp : paired Q R) (hs : State M)
    (hz : largeMean Q R M ≤ 1/5) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  Upper.information Weyl.small_region (by norm_num) hp hs hz

theorem small_product_iff (hp : paired Q R) (hs : State M)
    (hx : 0 < smallMean Q R M) (hz : largeMean Q R M ≤ 1/5) :
    defect Q R M = 0 ↔ M = productOfMarginals M :=
  Upper.product_iff Weyl.small_region (by norm_num) hp hs hx hz

theorem small_equality (hp : paired Q R) (hs : State M)
    (hz : largeMean Q R M ≤ 1/5) :
    defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M :=
  Upper.classification Weyl.small_region (by norm_num) hp hs hz

end CQC.Cover.Application

#print axioms CQC.Cover.Application.small_quantitative
#print axioms CQC.Cover.Application.small_relative
#print axioms CQC.Cover.Application.small_information
#print axioms CQC.Cover.Application.small_product_iff
#print axioms CQC.Cover.Application.small_equality
