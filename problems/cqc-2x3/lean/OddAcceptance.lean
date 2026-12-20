import CQC.OddScalar
import CQC.RotationGram

open CQC.Odd

-- Check the vanishing factor and the endpoints of the order weights.
example : ((2:ℝ)+1+1)*0*3 ≤ 0^(2+1)*3^(1+1)+(1:ℝ)*0+2*3 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    mixed_power (s:=0) (t:=3) (by norm_num) (by norm_num) 2 1

example : 2*((94/100:ℝ)^2+(106/100)^2) ≤ 5*(94/100)^2 :=
  chart_weight (by norm_num) (by norm_num) (by norm_num)

example : (10:ℝ)^2 ≤ 38*10^2-30*11^2 :=
  cap_cost (by norm_num) (by norm_num) (by norm_num)

example : (2-(1/16:ℝ)/(1/16))/(1/16) ≤ 1/(1/16) :=
  reciprocal_at (by norm_num) (by norm_num)

example (v : ℝ) : 0 ≤ 4 + 4*v + 1*v^2 :=
  quadratic_loss (by norm_num) (by norm_num) v

#print axioms CQC.Odd.square_support
#print axioms CQC.Odd.tangent_power
#print axioms CQC.Odd.quadratic_loss
#print axioms CQC.Odd.near_loss
#print axioms CQC.Odd.cancelled_loss
#print axioms CQC.Odd.normal_cross
#print axioms CQC.Odd.trial_cancellation
#print axioms CQC.Odd.trial_bound
#print axioms CQC.Odd.jordan_entry
#print axioms CQC.Odd.row_match
#print axioms CQC.Odd.transfer_coefficients
#print axioms CQC.Odd.rational_rotation
#print axioms CQC.Odd.cost_preserved
#print axioms CQC.Odd.two_orders
#print axioms CQC.Odd.chart_weight
#print axioms CQC.Odd.bits
#print axioms CQC.Odd.inverse_log_support
#print axioms CQC.Odd.mixed_power
#print axioms CQC.Odd.minor_expansion
#print axioms CQC.Odd.minor_lift
#print axioms CQC.Odd.reciprocal_at
#print axioms CQC.Odd.control_shift
#print axioms CQC.Odd.small_bits
#print axioms CQC.Odd.reciprocal_minor
#print axioms CQC.Odd.reciprocal_remainder
#print axioms CQC.Odd.cap_cost
#print axioms CQC.Odd.cap_bits
#print axioms CQC.Rotation.gram_sign
#print axioms CQC.Rotation.certificate_sign
