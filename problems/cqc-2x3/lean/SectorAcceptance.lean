import CQC.ThreeEstimates

/-! Independent statement checks and an exact, non-vacuous corner
from the published cover. The negative control corrupts the proposed
square-root lower bound. -/
namespace CQC.Cover
open Physical CQC.Entropy Geometry Margin
open scoped Matrix ComplexOrder

example : ∀ a b : ℝ, margin a b → ∀ x z : ℝ, a ≤ x → b ≤ z → x ≤ z →
    x^2+z^2 < 1 → Application.target x z := Plane.regional

theorem sample_corner : margin (coord 64467174) (coord 66000000) :=
  Margin.sound (c := ⟨100,⟨922605900228228893,2,2,4⟩⟩) (by decide +kernel)

example : Margin.test 64467174 66000000 ⟨100,⟨1000000000000000000,2,2,4⟩⟩ = false := by
  decide +kernel

example : Plane.Above (13/20) (33/50) ∧ (13/20:ℝ)^2+(33/50)^2 < 1 := by
  refine ⟨⟨_,_,sample_corner,?_,?_⟩,?_⟩ <;> norm_num [coord]

example (Q R : Setting) (M : Mat AB) (hp : unbiased Q.first R.first) (hs : State M)
    (hx : 13/20 ≤ smallMean Q R M) (hz : 33/50 ≤ largeMean Q R M) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M ∧
    (defect Q R M = 0 ↔ M = productOfMarginals M) := by
  have h : Plane.Above (smallMean Q R M) (largeMean Q R M) :=
    ⟨_,_,sample_corner,le_trans (by norm_num [coord]) hx,le_trans (by norm_num [coord]) hz⟩
  exact ⟨Plane.inequality hp hs h,Plane.equality hp hs h⟩

end CQC.Cover

#print axioms CQC.Cover.Physical.Bloch.plain
#print axioms CQC.Cover.Physical.Bloch.pure_circle
#print axioms CQC.Cover.Plane.unique_stationary
#print axioms CQC.Cover.Plane.support
#print axioms CQC.Cover.Plane.slack
#print axioms CQC.Cover.Plane.quantitative
#print axioms CQC.Cover.Plane.inequality
#print axioms CQC.Cover.Plane.equality
#print axioms CQC.Cover.Plane.regional
#print axioms CQC.Cover.sample_corner
#print axioms CQC.Cover.Application.all_from_three
