import CQC.CoverSurface
import CQC.HiddenComplete
import CQC.WeightCombined

/-! A lower bound on the Jensen difference after projecting a qubit onto two axes. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

open CQC.Hidden CQC.Hidden.Weights CQC.MomentLift Finset
variable {ι : Type*} [Fintype ι] {x z y : ℝ}

/-- Erasing the last component decreases the Holevo information.
We apply the existing ternary comparison twice, once with a zero middle
coordinate. Both uses allow singular states and zero masses. -/
theorem erase_third (Q : ClosedLaw ι x z y) :
    Hidden.holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) ≤ chi Q := by
  let P : ClosedLaw ι z 0 y := {
    p := Q.p, u := Q.v, v := fun _ => 0, w := Q.w
    pos := Q.pos, mass := Q.mass, first := Q.second
    second := by simp
    third := Q.third
    ball := fun i => by linarith only [Q.ball i,sq_nonneg (Q.u i)] }
  have t := discarded_coordinate P
  simp only [P,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero] at t
  have h : Hidden.holevo Q.p (fun _ => 0) 0 = 0 := by
    simp [Hidden.holevo,Hidden.energy,MomentLift.g]
  rw [h,sub_zero,← single_eq] at t
  have pos := (mul_nonneg cStar_pos.le (last_nonneg Q)).trans t
  exact sub_nonneg.mp ((mul_nonneg cStar_pos.le pos).trans (discarded_coordinate Q))

theorem planar_gap (Q : ClosedLaw ι x z y) :
    (∑ i, Q.p i * surface (Q.u i) (Q.v i)) - surface x z ≤
      chi Q - single Q.p Q.u x - single Q.p Q.v z := by
  refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right (erase_third Q) _) _)
  simp only [surface,single,Hidden.holevo,Hidden.energy,mul_sub,sum_sub_distrib,
    mul_left_comm (Q.p _) 2,← mul_sum]
  exact le_of_eq (by ring)

end CQC.Cover.Support
