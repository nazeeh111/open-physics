import CQC.SignalNumbers
import CQC.SignalExample

/-! Apply the four entropy enclosures to the two physical states.
The comparison of the two gaps is also a comparison of the two
quantum mutual informations because both pairs of tables agree. -/
noncomputable section
namespace CQC.TwoSignals.Example
open CQC.Cover CQC.Cover.Physical
open scoped Matrix ComplexOrder
set_option maxHeartbeats 5200000

theorem radius_product : Interval.radiusBand (u*v) :=
  Interval.radius (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

theorem quantum_interval :
    279225257/1000000000 < quantum (joint (u,-v)) - quantum (joint (u,v)) ∧
      quantum (joint (u,-v)) - quantum (joint (u,v)) < 279225258/1000000000 := by
  have hn : (-9/25:ℝ)^2+(-1/20:ℝ)^2+(-v)^2 = 1 := by
    rw [neg_sq]
    exact radii.2
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have ht : (1/2:ℝ) ≤ 1 := by norm_num
  have lo : overlap (11/25) (3/4) (-9/25) (-1/20) u (-v) = (8041/10000-u*v)/2 := by
    unfold overlap
    ring
  have hi : overlap (11/25) (3/4) (-9/25) (-1/20) u v = (8041/10000+u*v)/2 := by
    unfold overlap
    ring
  unfold joint
  rw [corner_info hp ht radii.1 hn,corner_info hp ht radii.1 radii.2,lo,hi]
  exact Interval.comparison radius_product

theorem gap_interval :
    279225257/1000000000 <
      defect first second (joint (u,-v)) - defect first second (joint (u,v)) ∧
    defect first second (joint (u,-v)) - defect first second (joint (u,v)) <
      279225258/1000000000 := by
  unfold defect
  rw [(data (u,-v)).1,(data (u,-v)).2,(data (u,v)).1,(data (u,v)).2,
    sub_sub_sub_cancel_right]
  exact quantum_interval

end CQC.TwoSignals.Example
#print axioms CQC.TwoSignals.Example.radius_product
#print axioms CQC.TwoSignals.Example.quantum_interval
#print axioms CQC.TwoSignals.Example.gap_interval
