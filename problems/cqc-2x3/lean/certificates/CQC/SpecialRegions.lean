import CQC.ClosedCapProved
import CQC.ClosedSmallProved
import CQC.TileTarget

/-! Use the two endpoint tests and the ten small-square tests. The
combined results retain both rectangle premises. -/
noncomputable section
namespace CQC.Cover.Application
open CQC.Cover.Physical CQC.Cover.Relative CQC.Entropy
open scoped Matrix ComplexOrder

variable {Q R : Setting} {M : Mat AB}

theorem cap_relative (hp : paired Q R) (hs : State M)
    (hz : 1999/2000 ≤ largeMean Q R M) :
    (regionalRate (1/500) Q R M / (1+regionalRate (1/500) Q R M)) *
      quantum M ≤ defect Q R M := by
  rcases (mean_order Q R M).1.eq_or_lt with h|h
  · have hr : regionalRate (1/500) Q R M = 0 := by rw [regionalRate,← h];ring
    rw [hr,zero_div,zero_mul]
    exact sub_nonneg.mpr (cap_information hp hs hz)
  exact regional_bound Q R hs (by norm_num) (cap_quantitative hp hs h hz)

theorem all_from_rectangle_inputs (atoms : AtomTests) (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    1/100000000000000 * reserve Q R M ≤ Real.log 2 * defect Q R M ∧
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M ∨ HasRecord Q M ∨ HasRecord R M) :=
  all_from_catalogue Weyl.Square.all_vertices Weyl.FinalH01.polynomial_test
    Weyl.FinalH00.polynomial_test atoms tiles hp hs

theorem relative_from_rectangle_inputs (atoms : AtomTests) (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    (Relative.rate Q R M / (1+Relative.rate Q R M))*quantum M ≤ defect Q R M :=
  relative_from_catalogue Weyl.Square.all_vertices Weyl.FinalH01.polynomial_test
    Weyl.FinalH00.polynomial_test atoms tiles hp hs

theorem cqc_bits_from_rectangle_inputs (atoms : AtomTests) (tiles : TileConditions) (hp : paired Q R) (hs : State M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M :=
  (all_from_rectangle_inputs atoms tiles hp hs).2.1

end CQC.Cover.Application

#print axioms CQC.Cover.Application.cap_relative
#print axioms CQC.Cover.Application.all_from_rectangle_inputs
#print axioms CQC.Cover.Application.relative_from_rectangle_inputs
#print axioms CQC.Cover.Application.cqc_bits_from_rectangle_inputs
