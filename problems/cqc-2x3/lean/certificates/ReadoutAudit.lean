import CQC.StripAttain
import CQC.StripRelease

/-! Recheck the exact maximum over finite posterior laws and the
conditional product inequalities in the same environment. -/
example (s : ℝ) (hs : 0 < s) (hd : s ≤ 1) :
    IsGreatest (CQC.Cover.Readout.values s) (CQC.Cover.Readout.best s) :=
  CQC.Cover.Readout.optimal hs hd

example : (2:ℝ)/100000000000000 < CQC.Cover.Readout.factor := by
  exact lt_of_lt_of_le (by norm_num) CQC.Cover.Readout.bracket.1

#print axioms CQC.Cover.Rigidity.closed_variance
#print axioms CQC.Cover.Rigidity.weighted_le
#print axioms CQC.Cover.Rigidity.weighted_gap
#print axioms CQC.Cover.Rigidity.sorted_weight
#print axioms CQC.Cover.Rigidity.product_le_weighted
#print axioms CQC.Cover.Rigidity.product_at
#print axioms CQC.Cover.Rigidity.radial_weight
#print axioms CQC.Cover.Rigidity.outer_weight
#print axioms CQC.Cover.Readout.energy_mono
#print axioms CQC.Cover.Readout.convex_cost
#print axioms CQC.Cover.Readout.disk_average
#print axioms CQC.Cover.Readout.capacity
#print axioms CQC.Cover.Readout.four_terms
#print axioms CQC.Cover.Readout.reciprocal_mix
#print axioms CQC.Cover.Readout.avg_pair
#print axioms CQC.Cover.Readout.denom_pos
#print axioms CQC.Cover.Readout.density_finite
#print axioms CQC.Cover.Readout.density_val
#print axioms CQC.Cover.Readout.density_mix
#print axioms CQC.Cover.Readout.slope_mix
#print axioms CQC.Cover.Readout.priced_finite
#print axioms CQC.Cover.Readout.priced_val
#print axioms CQC.Cover.Readout.mix_inside
#print axioms CQC.Cover.Readout.mix_closed
#print axioms CQC.Cover.Readout.increment_ends
#print axioms CQC.Cover.Readout.binary_eq
#print axioms CQC.Cover.Readout.formula
#print axioms CQC.Cover.Readout.ratio_bound
#print axioms CQC.Cover.Readout.normalize
#print axioms CQC.Cover.Readout.measured_bound
#print axioms CQC.Cover.Readout.values_upper
#print axioms CQC.Cover.Readout.two_labels
#print axioms CQC.Cover.Readout.optimal
#print axioms CQC.Cover.Readout.energy_convex
#print axioms CQC.Cover.Readout.jump_convex
#print axioms CQC.Cover.Readout.below_line
#print axioms CQC.Cover.Readout.log_two
#print axioms CQC.Cover.Readout.at_left
#print axioms CQC.Cover.Readout.at_right
#print axioms CQC.Cover.Readout.at_axis
#print axioms CQC.Cover.Readout.left_jump
#print axioms CQC.Cover.Readout.right_jump
#print axioms CQC.Cover.Readout.fixed_increment
#print axioms CQC.Cover.Readout.shorter_increment
#print axioms CQC.Cover.Readout.scaled_capacity
#print axioms CQC.Cover.Readout.endpoint_le
#print axioms CQC.Cover.Readout.decreasing
#print axioms CQC.Cover.Readout.endpoint_cap
#print axioms CQC.Cover.Readout.cutoff
#print axioms CQC.Cover.Rigidity.scaled_order
#print axioms CQC.Cover.Rigidity.high_product
#print axioms CQC.Cover.Readout.best_pos
#print axioms CQC.Cover.Readout.bracket
#print axioms CQC.Cover.Readout.ordered_cap
#print axioms CQC.Cover.Readout.pay_order
#print axioms CQC.Cover.Readout.exact_plane
#print axioms CQC.Cover.Boxes.Recorded.Concrete.cuts_checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.outside_radius
#print axioms CQC.Cover.Boxes.Recorded.Concrete.indexed_tiles
#print axioms CQC.Cover.Boxes.Recorded.Concrete.closed_span
#print axioms CQC.Cover.Boxes.Recorded.Concrete.locate_in
#print axioms CQC.Cover.Boxes.Recorded.Concrete.locate
#print axioms CQC.Cover.Rigidity.strong_outer
#print axioms CQC.Cover.Rigidity.strong_row
#print axioms CQC.Cover.Rigidity.strong_cap
#print axioms CQC.Cover.Rigidity.product_cases
#print axioms CQC.Cover.Rigidity.inner_from_table
#print axioms CQC.Cover.Rigidity.strong.weaken
#print axioms CQC.Cover.Rigidity.improved_from_table
#print axioms CQC.Cover.Support.inner_from_table
#print axioms CQC.Cover.Support.improved_from_table
#print axioms CQC.Cover.Readout.exact_from_table
#print axioms CQC.Cover.Support.exact_from_table
