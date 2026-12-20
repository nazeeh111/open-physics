import CQC.TwinBlocks
import CQC.TwinDual
import CQC.TwinEliminate
import CQC.TwinHessian
import CQC.TwinInterval
import CQC.TwinLoss
import CQC.TwinPencil
import CQC.TwinPlane
import CQC.TwinScores
import CQC.TwinSpatial
import CQC.TwinTransfer

/-! Closed cases and the axiom audit for the plane and extension lemmas. -/

open CQC.Twin

-- Zero width, nonzero quadratic coefficient.
example : 0 ≤ poly 0 0 1 0 :=
  poly_nonneg (l:=0) (r:=0) le_rfl le_rfl (by norm_num [poly]) (by norm_num [poly])
    (Or.inr (by norm_num))

-- A singular pencil with zero determinant and two positive leading minors.
example (s x y z : ℝ) (hl : 0 ≤ s^2) (hu : s^2 ≤ 1) :
    0 ≤ Pencil.form ⟨1,0,1,1,0,1,0,0⟩ s x y z := by
  apply Pencil.Pass.nonneg _ hl hu
  constructor <;> norm_num [Pencil.M,Pencil.U,Pencil.V,Pencil.P,Pencil.W,poly]

-- The coincidence of the two perturbed nodes costs nothing.
example (z u a : ℝ) :
    (u+a)^2/(2*(1-(0:ℝ)))*(z-z)+(u-a)^2/(2*(1+(0:ℝ)))*(z-z) = 0 := by
  ring

-- The third band includes the highest covered bias.
example : 674 + 79/100*price (coeff (150/1000)) (503/100) < 1300 :=
  (price_bound Band.high).2.2.2

-- A zero block probability.
example (x z y w : ℝ) : (mix 1 x y*mix 1 z w)^2 ≤ (mix 1 (x*z) (y*w))^2 := by
  simp [mix]

#print axioms CQC.Twin.mix
#print axioms CQC.Twin.mix_nonneg
#print axioms CQC.Twin.two_blocks
#print axioms CQC.Twin.weighted_identity
#print axioms CQC.Twin.mixed_cauchy
#print axioms CQC.Twin.direct_gain
#print axioms CQC.Twin.direct_sum
#print axioms CQC.Twin.equal_readout
#print axioms CQC.Twin.covariance
#print axioms CQC.Twin.cov_test
#print axioms CQC.Twin.shrink
#print axioms CQC.Twin.dual_frame
#print axioms CQC.Twin.leakage_CS
#print axioms CQC.Twin.pay
#print axioms CQC.Twin.use_frame
#print axioms CQC.Twin.normalize_cost
#print axioms CQC.Twin.optimal_variance
#print axioms CQC.Twin.before
#print axioms CQC.Twin.midway
#print axioms CQC.Twin.to_midway
#print axioms CQC.Twin.from_midway
#print axioms CQC.Twin.eliminate
#print axioms CQC.Twin.transform
#print axioms CQC.Twin.Hessian.reduced
#print axioms CQC.Twin.Hessian.determinant
#print axioms CQC.Twin.Hessian.reduce_inverse
#print axioms CQC.Twin.Hessian.binary_form
#print axioms CQC.Twin.Hessian.hessian_lower
#print axioms CQC.Twin.Hessian.scaled
#print axioms CQC.Twin.Hessian.scale_reduced
#print axioms CQC.Twin.Hessian.factor_one
#print axioms CQC.Twin.Hessian.monotone
#print axioms CQC.Twin.Hessian.averaged
#print axioms CQC.Twin.Hessian.far_case
#print axioms CQC.Twin.Interval.encl
#print axioms CQC.Twin.Interval.radius
#print axioms CQC.Twin.Interval.plus
#print axioms CQC.Twin.Interval.times
#print axioms CQC.Twin.Interval.mesh
#print axioms CQC.Twin.Interval.division
#print axioms CQC.Twin.Interval.positive_part
#print axioms CQC.Twin.variance
#print axioms CQC.Twin.complete
#print axioms CQC.Twin.keep_fraction
#print axioms CQC.Twin.mix_losses
#print axioms CQC.Twin.affineScore
#print axioms CQC.Twin.interpolate
#print axioms CQC.Twin.weight_interval
#print axioms CQC.Twin.ratioScore
#print axioms CQC.Twin.ratio_affine
#print axioms CQC.Twin.flag_identity
#print axioms CQC.Twin.flag_lower
#print axioms CQC.Twin.two_weighted
#print axioms CQC.Twin.cap
#print axioms CQC.Twin.line_pos
#print axioms CQC.Twin.line_nonneg
#print axioms CQC.Twin.poly
#print axioms CQC.Twin.bernstein
#print axioms CQC.Twin.chord
#print axioms CQC.Twin.poly_nonneg
#print axioms CQC.Twin.quad
#print axioms CQC.Twin.det
#print axioms CQC.Twin.schur_identity
#print axioms CQC.Twin.schur
#print axioms CQC.Twin.Pencil
#print axioms CQC.Twin.Pencil.M
#print axioms CQC.Twin.Pencil.W
#print axioms CQC.Twin.Pencil.U
#print axioms CQC.Twin.Pencil.V
#print axioms CQC.Twin.Pencil.P
#print axioms CQC.Twin.Pencil.form
#print axioms CQC.Twin.Pencil.Pass
#print axioms CQC.Twin.Pencil.minor
#print axioms CQC.Twin.Pencil.det_poly
#print axioms CQC.Twin.Pencil.Pass.nonneg
#print axioms CQC.Twin.eigen_plus
#print axioms CQC.Twin.eigen_minus
#print axioms CQC.Twin.projected_weights
#print axioms CQC.Twin.spectral_formula
#print axioms CQC.Twin.form
#print axioms CQC.Twin.expansion
#print axioms CQC.Twin.data_monotone
#print axioms CQC.Twin.normalize
#print axioms CQC.Twin.flag_nodes
#print axioms CQC.Twin.bound_node
#print axioms CQC.Twin.range_param
#print axioms CQC.Twin.len2
#print axioms CQC.Twin.row
#print axioms CQC.Twin.pair_identity
#print axioms CQC.Twin.pair_lower
#print axioms CQC.Twin.firstScore
#print axioms CQC.Twin.first_identity
#print axioms CQC.Twin.first_lower
#print axioms CQC.Twin.target
#print axioms CQC.Twin.target_val
#print axioms CQC.Twin.reduced
#print axioms CQC.Twin.reduced_eq
#print axioms CQC.Twin.Spatial
#print axioms CQC.Twin.Spatial.table
#print axioms CQC.Twin.Spatial.along
#print axioms CQC.Twin.Spatial.cost
#print axioms CQC.Twin.Spatial.slope
#print axioms CQC.Twin.Spatial.evaluation
#print axioms CQC.Twin.Spatial.scale
#print axioms CQC.Twin.Spatial.scale_mono
#print axioms CQC.Twin.Spatial.Cell
#print axioms CQC.Twin.Spatial.Cell.bound
#print axioms CQC.Twin.Spatial.weight
#print axioms CQC.Twin.Spatial.weight_eq
#print axioms CQC.Twin.Spatial.tangent_cap
#print axioms CQC.Twin.Spatial.endpoint
#print axioms CQC.Twin.Spatial.lower_slopes
#print axioms CQC.Twin.reserve
#print axioms CQC.Twin.small_ratio
#print axioms CQC.Twin.reserve_bound
#print axioms CQC.Twin.small_flag
#print axioms CQC.Twin.column_bound
#print axioms CQC.Twin.coeff
#print axioms CQC.Twin.price
#print axioms CQC.Twin.Band
#print axioms CQC.Twin.price_bound
#print axioms CQC.Twin.price_apply
#print axioms CQC.Twin.plane_transfer
#print axioms CQC.Twin.lift_transfer
#print axioms CQC.Twin.zero_case
