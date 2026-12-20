import CQC.RotationSchur
import CQC.RotationWeight
import CQC.RotationGram
import CQC.RotationBound
import CQC.RotationSharp
import CQC.RotationBand

open CQC.Rotation

-- The equal and opposite frequency cases and the closed endpoint of
-- the weight interval. This exercises the definition at zero.
example : densityFT (0:ℝ) = 1 := by simp [densityFT]

example : 1 / Real.cosh 0 ≤ tilted 0 (9/10) (4*(1:ℝ)/(3+1)) (2/5) :=
  tilted_lower (by norm_num) (by norm_num)
    (parameter_range (d:=1) (by norm_num) (by norm_num)).1
    (parameter_range (d:=1) (by norm_num) (by norm_num)).2 (by norm_num)

example : densityFT (9/10) * densityFT (9/10) ≤
    (densityFT (9/10+9/10) + densityFT (9/10-9/10))/2 :=
  density_shift_self (by norm_num)

-- A singular Hermitian form, and a positive form with a genuinely
-- imaginary entry.
example (x y z w : ℝ) : 0 ≤ form 0 0 0 4 x y z w :=
  minors (by norm_num) (by norm_num) (by norm_num [det]) x y z w

example (x y z w : ℝ) : 0 ≤ form 2 1 1 1 x y z w :=
  minors (by norm_num) (by norm_num) (by norm_num [det]) x y z w

example : 0 ≤ ((13:ℝ)/100) * (19/5 - (-19/5)) * (19/5 - 19/5) :=
  interval_weight (by norm_num) (by norm_num) (by norm_num)

-- The two angular cases meet at the threshold. Check the upper
-- boundary and the ratio of opposite corners as well.
example : (4:ℝ)*1^2+11*(1/5+51/100)^2 ≤ 99/10 := by
  norm_num

example : (4:ℝ)*(7/10)^2+11*(3/10+51/100)^2 ≤ 99/10 := by
  apply joint_angular_cost <;> norm_num

example : (99:ℝ)/100*(1-(408/1000)^2) ≤ 1-(411/1000)^2 :=
  corner_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {vx vz h n t q gram cost : ℝ}
    (hx : vx+11*n^2 ≤ 99/10*t^2)
    (hq : 0 ≤ q) (hz : q ≤ 4*h+1451/1000*n)
    (hv : vz = q^2) (hg : 0 ≤ gram)
    (hc : gram+(2*h^2+99/100*t^2)/10000 ≤ cost) :
    (vx+vz)/100000 ≤ cost := sharp_corner hx hq hz hv hg hc

-- Product case and the conversion to a bound in bits.
example (g : ℝ) (hg : Real.exp (-(Real.log 2*g)) ≤ 1) :
    ((0:ℝ)+0)/(100000*Real.log 2) ≤ g := by
  apply sharp_gap_bits (fun _ : Fin 1 => 1) (fun _ => 0) (z:=1)
  · intro i
    norm_num
  · simp
  · intro i
    norm_num
  · simp
  · exact hg

-- Band endpoints, a mixture and a point between the old squares.
example : ∃ p ∈ mesh, segment 430 p.1 p.2 :=
  mesh_cover (by norm_num) (by norm_num)

example : 3975/10000 ≤ (3975/10000:ℝ) ∧
    (4025/10000:ℝ) ≤ 4575/10000 ∧
    (0:ℝ) ≤ (4025/10000-3975/10000)/2 ∧
    ((4025/10000-3975/10000)/2:ℝ) ≤ 1/400 :=
  band_parameters (by norm_num) (abs_le.mpr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)

example {e x y : ℝ} (h : e ≤ x) (j : e ≤ y) :
    e ≤ mix (1/3) x y :=
  mix_lower (by norm_num) (by norm_num) h j

example {vx vz h n t q gram cost : ℝ}
    (hx : vx+11*n^2 ≤ 99/10*t^2) (hq : 0 ≤ q)
    (hz : q ≤ 4*h+1455/1000*n) (hv : vz = q^2)
    (hg : 0 ≤ gram) (hc : gram+(2*h^2+99/100*t^2)/50000 ≤ cost) :
    (vx+vz)/500000 ≤ cost := band_corner hx hq hz hv hg hc

#print axioms CQC.Rotation.sq_nonneg_pair
#print axioms CQC.Rotation.complete
#print axioms CQC.Rotation.minors
#print axioms CQC.Rotation.shear
#print axioms CQC.Rotation.add_forms
#print axioms CQC.Rotation.charge
#print axioms CQC.Rotation.skew_reserve
#print axioms CQC.Rotation.schur_identity
#print axioms CQC.Rotation.schur
#print axioms CQC.Rotation.rotation_budget
#print axioms CQC.Rotation.hyperbolic_first
#print axioms CQC.Rotation.hyperbolic_second
#print axioms CQC.Rotation.hyperbolic_third
#print axioms CQC.Rotation.tangent_lower
#print axioms CQC.Rotation.diagonal_shift
#print axioms CQC.Rotation.slope_deriv
#print axioms CQC.Rotation.slope_order
#print axioms CQC.Rotation.density_even
#print axioms CQC.Rotation.density_sech
#print axioms CQC.Rotation.higher_sech
#print axioms CQC.Rotation.density_shift_strict
#print axioms CQC.Rotation.density_shift_self
#print axioms CQC.Rotation.density_shift
#print axioms CQC.Rotation.tilted_lower
#print axioms CQC.Rotation.entry_bound
#print axioms CQC.Rotation.parameter_range
#print axioms CQC.Rotation.factor_identity
#print axioms CQC.Rotation.residual_pair
#print axioms CQC.Rotation.residual_sign
#print axioms CQC.Rotation.gram_sign
#print axioms CQC.Rotation.interval_weight
#print axioms CQC.Rotation.certificate_sign
#print axioms CQC.Rotation.shear_isometry
#print axioms CQC.Rotation.trig_bounds
#print axioms CQC.Rotation.offdiag_charge
#print axioms CQC.Rotation.charge_matrix
#print axioms CQC.Rotation.three_norms
#print axioms CQC.Rotation.variance_cap
#print axioms CQC.Rotation.lower_at_corner
#print axioms CQC.Rotation.averaged_cost
#print axioms CQC.Rotation.gap_in_bits
#print axioms CQC.Rotation.upper_half_angle
#print axioms CQC.Rotation.corner_ratio
#print axioms CQC.Rotation.angular_cos_upper
#print axioms CQC.Rotation.joint_angular_cost
#print axioms CQC.Rotation.variance_sum_x
#print axioms CQC.Rotation.variance_z
#print axioms CQC.Rotation.sharp_corner
#print axioms CQC.Rotation.sharp_gap_bits
#print axioms CQC.Rotation.mix_nonneg
#print axioms CQC.Rotation.mix_lower
#print axioms CQC.Rotation.combine_comparisons
#print axioms CQC.Rotation.band_parameters
#print axioms CQC.Rotation.band_distance
#print axioms CQC.Rotation.mesh_width
#print axioms CQC.Rotation.mesh_cover
#print axioms CQC.Rotation.band_corner_ratio
#print axioms CQC.Rotation.band_cos
#print axioms CQC.Rotation.band_cost
#print axioms CQC.Rotation.band_variance_z
#print axioms CQC.Rotation.band_corner
#print axioms CQC.Rotation.band_gap_bits
