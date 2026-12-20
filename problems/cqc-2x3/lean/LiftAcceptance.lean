import CQC.LiftBounds
import CQC.LiftEnds
import CQC.LiftRate
import CQC.LiftSeries

/-! Tests at a zero weight, both endpoints of the orientation interval,
a tied spectral boundary and the residual budget. -/
open CQC.Lift Real

example : phi 0 = 0 := phi_zero

example : entropy 0 = 0 := by
  simp [entropy,phi]

example : 0 < first 0 := by
  exact lt_trans (by norm_num) (first_positive (by norm_num) (by norm_num))

example : 0 < last 1 := by
  exact lt_trans (by norm_num) (last_positive (by norm_num) (by norm_num))

example : 1-(1:ℝ)/2-1/4 = 1/4 := by norm_num

example : 0 ≤ (1:ℝ)/4-1/4 ∧ 1/4 ≤ 1-(1:ℝ)/2-1/4 ∧ 1/4 ≤ (1:ℝ)/2+(1/4-1/4) ∧
    (1:ℝ)/4-1/4 ≤ 1-1/4 ∧ (1:ℝ)/4 ≤ 1-1/4 ∧
    (1-(1:ℝ)/2-1/4)+(1/2+(1/4-1/4))+1/4 = 1 :=
  matching_order le_rfl (by norm_num) le_rfl (by norm_num)

example {d : ℝ} (h : 0 < d) (hd : d ≤ 1/4) :
    phi (1/2) + phi 0 - phi (1/2+0) ≤ 0*log (1/2/d)+d*(1+log (3/2)) :=
  matching_small le_rfl h.le (by linarith) h

example {x z y : ℝ} (h : x+79/100*z ≤ y) (h' : z+79/100*x ≤ y)
    (hx : x ≤ 193/100) : x+z-y ≤ 41/100 :=
  residual h h' (Or.inl hx)

#print axioms CQC.Lift.coefficient
#print axioms CQC.Lift.orientation_square
#print axioms CQC.Lift.weighted_det
#print axioms CQC.Lift.lower_quadratic
#print axioms CQC.Lift.weighted_pair
#print axioms CQC.Lift.residual
#print axioms CQC.Lift.projection
#print axioms CQC.Lift.projection_cost
#print axioms CQC.Lift.tail_fraction
#print axioms CQC.Lift.combine
#print axioms CQC.Lift.tails
#print axioms CQC.Lift.uniform_entropy
#print axioms CQC.Lift.first
#print axioms CQC.Lift.last
#print axioms CQC.Lift.first_positive
#print axioms CQC.Lift.last_positive
#print axioms CQC.Lift.first_endpoint
#print axioms CQC.Lift.last_endpoint
#print axioms CQC.Lift.factor
#print axioms CQC.Lift.phi
#print axioms CQC.Lift.entropy
#print axioms CQC.Lift.phi_zero
#print axioms CQC.Lift.phi_le
#print axioms CQC.Lift.entropy_diff
#print axioms CQC.Lift.uniform_lower
#print axioms CQC.Lift.matching_order
#print axioms CQC.Lift.split_log
#print axioms CQC.Lift.ratio_le
#print axioms CQC.Lift.remainder
#print axioms CQC.Lift.matching_small
#print axioms CQC.Lift.matching_bound
#print axioms CQC.Lift.first_negative
#print axioms CQC.Lift.scaled_term
#print axioms CQC.Lift.one_turn
#print axioms CQC.Lift.one_turn_interval
#print axioms CQC.Lift.normalized
