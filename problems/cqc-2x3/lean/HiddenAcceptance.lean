import CQC.HiddenBest
import CQC.WeightCombined

/-! The endpoint sample has two opposite pure qubit states and a
zero-probability entry. The coefficient and the estimates below
are the proved ones, with no assumptions on the subdivision. -/

open CQC.Hidden
noncomputable section

private def endpoint : ClosedLaw (Fin 3) 0 0 0 where
  p := ![1/2,1/2,0]
  u := ![0,0,1]
  v := ![1,-1,0]
  w := ![0,0,0]
  pos := by intro i; fin_cases i <;> norm_num
  mass := by norm_num [Fin.sum_univ_succ]
  first := by norm_num [Fin.sum_univ_succ]
  second := by norm_num [Fin.sum_univ_succ]
  third := by norm_num [Fin.sum_univ_succ]
  ball := by intro i; fin_cases i <;> norm_num

example : cStar*((∑ i, endpoint.p i*(endpoint.w i^2*f (endpoint.v i^2))) - 0^2*f (0^2)) ≤
      2*(holevo endpoint.p (fun i => endpoint.u i^2+endpoint.v i^2+endpoint.w i^2)
        (0^2+0^2+0^2) -
        holevo endpoint.p (fun i => endpoint.u i^2+endpoint.v i^2) (0^2+0^2)) :=
  weighted_coordinate endpoint

example : 790674/1000000 < cStar+1/1000000 ∧ cStar < 790682/1000000 := by
  have hl := root_spec.2.2.2.1
  have hr := root_spec.2.2.2.2
  unfold ca at hl
  unfold cb at hr
  constructor <;> linarith

end

#print axioms CQC.Hidden.deriv_f
#print axioms CQC.Hidden.deriv_D
#print axioms CQC.Hidden.deriv_E
#print axioms CQC.Hidden.D_strict
#print axioms CQC.Hidden.E_strict
#print axioms CQC.Hidden.denom_pos
#print axioms CQC.Hidden.deriv_axis
#print axioms CQC.Hidden.root_value
#print axioms CQC.Hidden.minimum
#print axioms CQC.Hidden.convex_of_pairs
#print axioms CQC.Hidden.gain_pairs
#print axioms CQC.Hidden.cost_pairs
#print axioms CQC.Hidden.sharp_gain
#print axioms CQC.Hidden.sharp_cost
#print axioms CQC.Hidden.line_endpoint
#print axioms CQC.Hidden.InBox.s0
#print axioms CQC.Hidden.InBox.sL
#print axioms CQC.Hidden.InBox.tU
#print axioms CQC.Hidden.InBox.t1
#print axioms CQC.Hidden.InBox.sP
#print axioms CQC.Hidden.InBox.sH
#print axioms CQC.Hidden.InBox.s1
#print axioms CQC.Hidden.InBox.d0
#print axioms CQC.Hidden.InBox.e0
#print axioms CQC.Hidden.InBox.d1
#print axioms CQC.Hidden.InBox.e1
#print axioms CQC.Hidden.InBox.d2
#print axioms CQC.Hidden.InBox.du2
#print axioms CQC.Hidden.InBox.dB
#print axioms CQC.Hidden.InBox.eB
#print axioms CQC.Hidden.InBox.Xl
#print axioms CQC.Hidden.InBox.Xu
#print axioms CQC.Hidden.InBox.Yl
#print axioms CQC.Hidden.InBox.s_bound
#print axioms CQC.Hidden.InBox.j_bound
#print axioms CQC.Hidden.InBox.r_bound
#print axioms CQC.Hidden.mean_closed
#print axioms CQC.Hidden.energy_all
#print axioms CQC.Hidden.diff_all
#print axioms CQC.Hidden.fourth_all
#print axioms CQC.Hidden.radial_limit
#print axioms CQC.Hidden.closed_gain
#print axioms CQC.Hidden.closed_quadratic
#print axioms CQC.Hidden.sandwich_increment
#print axioms CQC.Hidden.eventually_small
#print axioms CQC.Hidden.limit_increment
#print axioms CQC.Hidden.gain_limit
#print axioms CQC.Hidden.cost_limit
#print axioms CQC.Hidden.root_spec
#print axioms CQC.Hidden.cStar_pos
#print axioms CQC.Hidden.cStar_lt
#print axioms CQC.Hidden.disk_checked
#print axioms CQC.Hidden.upper_checked
#print axioms CQC.Hidden.discarded_coordinate
#print axioms CQC.Hidden.weighted_coordinate
#print axioms CQC.Hidden.weighted_convex
#print axioms CQC.Hidden.Cert.combine
#print axioms CQC.Hidden.Cert.complete
#print axioms CQC.Hidden.deriv_fp
#print axioms CQC.Hidden.fp_pos
#print axioms CQC.Hidden.fp_le
#print axioms CQC.Hidden.tangent_radial
#print axioms CQC.Hidden.tangent_pair
#print axioms CQC.Hidden.tangent_derivs
#print axioms CQC.Hidden.Cert.left_child
#print axioms CQC.Hidden.Cert.right_child
#print axioms CQC.Hidden.Cert.middle_child
#print axioms CQC.Hidden.Cert.split_hit
#print axioms CQC.Hidden.Cert.at_box
#print axioms CQC.Hidden.Cert.check_yields
#print axioms CQC.Hidden.Cert.hit_unit
#print axioms CQC.Hidden.quo_pos
#print axioms CQC.Hidden.dL_pos
#print axioms CQC.Hidden.eL_pos
#print axioms CQC.Hidden.dL_id
#print axioms CQC.Hidden.dU_id
#print axioms CQC.Hidden.eL_id
#print axioms CQC.Hidden.eU_id
#print axioms CQC.Hidden.d_bounds
#print axioms CQC.Hidden.e_bounds
#print axioms CQC.Hidden.d_interval
#print axioms CQC.Hidden.e_interval
#print axioms CQC.Hidden.rad_sq
#print axioms CQC.Hidden.rad_dot
#print axioms CQC.Hidden.rad_disk
#print axioms CQC.Hidden.mean_ball
#print axioms CQC.Hidden.rad_mean
#print axioms CQC.Hidden.average_upper
#print axioms CQC.Hidden.integrated_point
#print axioms CQC.Hidden.H_slope
#print axioms CQC.Hidden.cont_H
#print axioms CQC.Hidden.cont_f
#print axioms CQC.Hidden.deriv_g
#print axioms CQC.Hidden.cont_energy
#print axioms CQC.Hidden.deriv_energy
#print axioms CQC.Hidden.segment
#print axioms CQC.Hidden.cont_layer
#print axioms CQC.Hidden.integral_layer
#print axioms CQC.Hidden.quartic_support
#print axioms CQC.Hidden.quartic_average
#print axioms CQC.Hidden.mean_sq
#print axioms CQC.Hidden.denom4_pos
#print axioms CQC.Hidden.denom_mean
#print axioms CQC.Hidden.layers
#print axioms CQC.Hidden.integrable_layer
#print axioms CQC.Hidden.integrable_cost
#print axioms CQC.Hidden.integral_cost
#print axioms CQC.Hidden.diff_average
#print axioms CQC.Hidden.holevo_gain
#print axioms CQC.Hidden.hidden_quadratic
#print axioms CQC.Hidden.cost_in_bits
#print axioms CQC.Hidden.rad2_mono
#print axioms CQC.Hidden.rad2_ge
#print axioms CQC.Hidden.rad2_lt
#print axioms CQC.Hidden.rad2_le
#print axioms CQC.Hidden.radial_drop
#print axioms CQC.Hidden.secant
#print axioms CQC.Hidden.floor_lower
#print axioms CQC.Hidden.Cert.val0
#print axioms CQC.Hidden.Cert.val1
#print axioms CQC.Hidden.Cert.val2
#print axioms CQC.Hidden.Cert.val3
#print axioms CQC.Hidden.Cert.val4
#print axioms CQC.Hidden.Cert.val8
#print axioms CQC.Hidden.Cert.not_ble_val
#print axioms CQC.Hidden.Cert.radius_val
#print axioms CQC.Hidden.Cert.avg_val
#print axioms CQC.Hidden.Cert.center_val
#print axioms CQC.Hidden.Cert.floor_val
#print axioms CQC.Hidden.Cert.near_val
#print axioms CQC.Hidden.Cert.patch_val
#print axioms CQC.Hidden.Cert.ok_val
#print axioms CQC.Hidden.deriv_pol
#print axioms CQC.Hidden.ql_pos
#print axioms CQC.Hidden.qu_pos
#print axioms CQC.Hidden.residual_l
#print axioms CQC.Hidden.residual_u
#print axioms CQC.Hidden.deriv_bound
#print axioms CQC.Hidden.bound_l
#print axioms CQC.Hidden.bound_u
#print axioms CQC.Hidden.f_bounds
#print axioms CQC.Hidden.v_sign
#print axioms CQC.Hidden.interior_line
#print axioms CQC.Hidden.supports
#print axioms CQC.Hidden.fourth_eq
#print axioms CQC.Hidden.fourth_int
#print axioms CQC.Hidden.fourth_integrable
#print axioms CQC.Hidden.f_integral
#print axioms CQC.Hidden.integral_fourth
#print axioms CQC.Hidden.pairwise_ball
#print axioms CQC.Hidden.fourth_point
#print axioms CQC.Hidden.step4_mean
#print axioms CQC.Hidden.integrable_step4
#print axioms CQC.Hidden.integral_step4
#print axioms CQC.Hidden.excess4_mean
#print axioms CQC.Hidden.quadratic_gain
#print axioms CQC.Hidden.lower_A
#print axioms CQC.Hidden.upper_A
#print axioms CQC.Hidden.rel
#print axioms CQC.Hidden.strip
#print axioms CQC.Hidden.e_floor
#print axioms CQC.Hidden.d_ceil
#print axioms CQC.Hidden.av_mono
#print axioms CQC.Hidden.xx_mono
#print axioms CQC.Hidden.yy_mono
#print axioms CQC.Hidden.av_D
#print axioms CQC.Hidden.axis_low
#print axioms CQC.Hidden.axis_rising
#print axioms CQC.Hidden.axis_falling
#print axioms CQC.Hidden.refine_id
#print axioms CQC.Hidden.center_le
#print axioms CQC.Hidden.InBox.near_bound
#print axioms CQC.Hidden.InBox.av_limit
#print axioms CQC.Hidden.InBox.ratio_floor
#print axioms CQC.Hidden.InBox.slope_bound
#print axioms CQC.Hidden.InBox.refined
#print axioms CQC.Hidden.InBox.yields
#print axioms CQC.Hidden.ca_pos
#print axioms CQC.Hidden.cb_lt
#print axioms CQC.Hidden.ca_le_cb
#print axioms CQC.Hidden.root_unique
#print axioms CQC.Hidden.optimal_mono
#print axioms CQC.Hidden.root_exists
#print axioms CQC.Hidden.Cert.pos
#print axioms CQC.Hidden.Cert.nval
#print axioms CQC.Hidden.Cert.fr_val
#print axioms CQC.Hidden.Cert.add_val
#print axioms CQC.Hidden.Cert.sub_val
#print axioms CQC.Hidden.Cert.mul_val
#print axioms CQC.Hidden.Cert.inv_val
#print axioms CQC.Hidden.Cert.div_val
#print axioms CQC.Hidden.Cert.sq_val
#print axioms CQC.Hidden.Cert.ble_val
#print axioms CQC.Hidden.Cert.low_val
#print axioms CQC.Hidden.Cert.high_val
#print axioms CQC.Hidden.Cert.pol_val
#print axioms CQC.Hidden.Cert.fl_val
#print axioms CQC.Hidden.Cert.fu_val
#print axioms CQC.Hidden.Cert.dl_val
#print axioms CQC.Hidden.Cert.du_val
#print axioms CQC.Hidden.Cert.el_val
#print axioms CQC.Hidden.Cert.eu_val
#print axioms CQC.Hidden.Cert.ca_val
#print axioms CQC.Hidden.Cert.cb_val
#print axioms CQC.Hidden.f_mono
#print axioms CQC.Hidden.M_lower
#print axioms CQC.Hidden.M_pos
#print axioms CQC.Hidden.fp_sub
#print axioms CQC.Hidden.M_axis
#print axioms CQC.Hidden.axis_identity
#print axioms CQC.Hidden.axis_test
#print axioms CQC.Hidden.line_test
#print axioms CQC.Hidden.prime_ray
#print axioms CQC.Hidden.second_ray
#print axioms CQC.Hidden.second_nonneg
#print axioms CQC.Hidden.ray_bound
#print axioms CQC.Hidden.av_pos
#print axioms CQC.Hidden.reduced_nonneg
#print axioms CQC.Hidden.expand_disk
#print axioms CQC.Hidden.square_identity
#print axioms CQC.Hidden.minor_of_disk
#print axioms CQC.Hidden.horizontal
#print axioms CQC.Hidden.upper_test
#print axioms CQC.Hidden.root_upper
#print axioms CQC.Hidden.sharp_ensemble
#print axioms CQC.Hidden.Weights.relative_columns
#print axioms CQC.Hidden.Weights.crossed_columns
#print axioms CQC.Hidden.Weights.single_nonneg
#print axioms CQC.Hidden.Weights.last_nonneg
#print axioms CQC.Hidden.Weights.relative_bound
#print axioms CQC.Hidden.Weights.crossed_bound
#print axioms CQC.Hidden.Weights.from_third
#print axioms CQC.Hidden.Weights.from_crossed
#print axioms CQC.Hidden.Weights.g_abs
#print axioms CQC.Hidden.Weights.line_deriv
#print axioms CQC.Hidden.Weights.r2_pos
#print axioms CQC.Hidden.Weights.r2_deriv
#print axioms CQC.Hidden.Weights.dot_deriv
#print axioms CQC.Hidden.Weights.g_signed
#print axioms CQC.Hidden.Weights.radial_derivs
#print axioms CQC.Hidden.Weights.det_ident
#print axioms CQC.Hidden.Weights.two_axes
#print axioms CQC.Hidden.Weights.swapped
#print axioms CQC.Hidden.Weights.pot_jensen
#print axioms CQC.Hidden.Weights.g_cont
#print axioms CQC.Hidden.Weights.pot_closed
#print axioms CQC.Hidden.Weights.single_eq
#print axioms CQC.Hidden.Weights.weights
#print axioms CQC.Hidden.Weights.diagonal_le
#print axioms CQC.Hidden.Weights.compression
#print axioms CQC.Hidden.Weights.three_axes
#print axioms CQC.Hidden.Weights.relative_good
#print axioms CQC.Hidden.Weights.ql_le_pl
#print axioms CQC.Hidden.Weights.square_sum
#print axioms CQC.Hidden.Weights.left_nonneg
#print axioms CQC.Hidden.Weights.quad_nonneg
#print axioms CQC.Hidden.Weights.affine_bound
#print axioms CQC.Hidden.Weights.fp_identity
#print axioms CQC.Hidden.Weights.diag_nonneg
#print axioms CQC.Hidden.Weights.variations
#print axioms CQC.Hidden.Weights.concave_along
#print axioms CQC.Hidden.Weights.through_ball
#print axioms CQC.Hidden.Weights.support
#print axioms CQC.Hidden.Weights.crossed_good
