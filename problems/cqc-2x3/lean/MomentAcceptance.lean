import CQC.MomentCost
import CQC.MomentReal

/-! Concrete boundary, empty-column and zero-coordinate checks. -/

open CQC.MomentLift
open CQC.MomentCost
noncomputable section

private def table : CQC.BiasSum.Table (Fin 3) (1/5) (1/5) where
  w := ![1/2,1/2,0]
  u := ![3/5,-1/5,0]
  v := ![1/10,3/10,0]
  pos := by intro i; fin_cases i <;> norm_num
  mass := by norm_num [Fin.sum_univ_succ]
  first := by norm_num [Fin.sum_univ_succ]
  second := by norm_num [Fin.sum_univ_succ]
  disk := by intro i; fin_cases i <;> norm_num

example : 2*gamma (1/5) (1/5)*(1/5)*table.gap moment ≤ table.gap B₀ := by
  have h : ∀ i, table.u i ^ 2 + table.v i ^ 2 < 1 := by
    intro i
    fin_cases i <;> norm_num [table]
  exact (real_scalar table h (by norm_num) (by norm_num)).2.2

example {u v : ℝ} (h : u^2+v^2 ≤ 1) : K 1 1 u v ≤ K 1 1 (1/5) (1/5) +
    m 1 1 (1/5) (1/5)*(u-1/5) + m 1 1 (1/5) (1/5)*(v-1/5) :=
  support zero_le_one le_rfl zero_le_one le_rfl (by norm_num) (by norm_num) h

example : gamma 0 (1/5) = 0 := by simp [gamma]

example : B₀ 0 0 = 0 := by norm_num [B₀,H,g]

example : 0 < K 0 0 0 0 :=
  positive le_rfl zero_le_one le_rfl zero_le_one (by norm_num)

example (d f : Data) (i j L : ℝ)
    (hc : ∀ l g m h, corner l g → corner m h →
      L/2000 ≤ paired d f l g m h i j) :
    L/2000 ≤ paired d f 1 0 (41/40) (87/10000) i j :=
  both d f i j L hc (by norm_num [box]) (by norm_num [box])

end

#print axioms CQC.MomentLift.kernel_pos
#print axioms CQC.MomentLift.slope_bound
#print axioms CQC.MomentLift.remainder
#print axioms CQC.MomentLift.curvature
#print axioms CQC.MomentLift.distance
#print axioms CQC.MomentLift.disk
#print axioms CQC.MomentLift.positive
#print axioms CQC.MomentLift.support

#print axioms CQC.MomentLift.law_probability
#print axioms CQC.MomentLift.unit_power
#print axioms CQC.MomentLift.square_power
#print axioms CQC.MomentLift.integrable_powerPair
#print axioms CQC.MomentLift.origin
#print axioms CQC.MomentLift.derivative
#print axioms CQC.MomentLift.inner_integral

#print axioms CQC.MomentLift.average_K
#print axioms CQC.MomentLift.perspective
#print axioms CQC.MomentLift.kernel_moment
#print axioms CQC.MomentLift.params
#print axioms CQC.MomentLift.continuous_integrand
#print axioms CQC.MomentLift.integrable_kernel
#print axioms CQC.MomentLift.mixed_moment

#print axioms CQC.MomentLift.reciprocal
#print axioms CQC.MomentLift.bracket
#print axioms CQC.MomentLift.range_average
#print axioms CQC.MomentLift.bounds
#print axioms CQC.MomentLift.uniform

#print axioms CQC.MomentLift.signed_deriv
#print axioms CQC.MomentLift.scaled_sq
#print axioms CQC.MomentLift.scale_A
#print axioms CQC.MomentLift.circ_deriv
#print axioms CQC.MomentLift.slope_cont
#print axioms CQC.MomentLift.radial_cont
#print axioms CQC.MomentLift.radial_deriv
#print axioms CQC.MomentLift.denom_integrable
#print axioms CQC.MomentLift.density_integrable
#print axioms CQC.MomentLift.integral_entropy
#print axioms CQC.MomentLift.integral_H

#print axioms CQC.MomentLift.unit_integral
#print axioms CQC.MomentLift.expand_integrand
#print axioms CQC.MomentLift.slice
#print axioms CQC.MomentLift.real_integral
#print axioms CQC.MomentLift.separate
#print axioms CQC.MomentLift.identify
#print axioms CQC.MomentLift.real_scalar

#print axioms CQC.MomentCost.slope
#print axioms CQC.MomentCost.norm_test
#print axioms CQC.MomentCost.square_cost
#print axioms CQC.MomentCost.weighted_cost
#print axioms CQC.MomentCost.skew
#print axioms CQC.MomentCost.translate
#print axioms CQC.MomentCost.first_coordinate
#print axioms CQC.MomentCost.second_coordinate
#print axioms CQC.MomentCost.extend
#print axioms CQC.MomentCost.both
#print axioms CQC.MomentCost.bits
