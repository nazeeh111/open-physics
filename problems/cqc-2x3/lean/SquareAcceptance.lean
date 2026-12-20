import CQC.RayLink
import CQC.RaySharp

/-! Exact boundary cases, equality witnesses and declaration audit. -/

noncomputable section
open CQC.Ray

example : (columns (fun _ : Fin 3 => 0) (fun _ => 0)).low = 0 := by
  simp [columns,Form.low,Form.gap]

example : (Form.mk 1 1 1).low = 0 := by
  have h := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  rw [show (2 : ℝ)^2 = 4 by norm_num] at h
  norm_num [Form.low,Form.gap,h]

example (v : Fin 2 → ℂ) (w : Fin 2 → ℂ) :
    (columns v w).low ≤ ∑ i, (‖v i‖^2 + ‖w i‖^2) := by
  simpa using column_loss v w (fun _ => 0) 0 0

example : ∃ p q : Grid → ℝ, (joint p q).low = 24 ∧
    cost (fun i => subform (firstGrid i) p q) +
      cost (fun i => subform (otherGrid i) p q) =
      24*(2-Real.sqrt (8/3)) := by
  have h := attains (β := 1) (by norm_num) (L := Real.sqrt (8/3))
    (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  simpa only [one_mul,show (1:ℝ)+1=2 by norm_num] using h

example : ∃ p q : Grid → ℝ, (joint p q).low = 24 ∧
    cost (fun i => subform (firstGrid i) p q) +
      2/5 * cost (fun i => subform (otherGrid i) p q) =
      24*(1+2/5-Real.sqrt (107/3)/5) := by
  rw [← first_factor]
  exact attains (by norm_num) (factor_pos (by norm_num))
    (by unfold factor; rw [Real.sq_sqrt (by norm_num)])

end

#print axioms CQC.Ray.Form
#print axioms CQC.Ray.Form.val
#print axioms CQC.Ray.Form.gap
#print axioms CQC.Ray.Form.low
#print axioms CQC.Ray.Form.gap_sq
#print axioms CQC.Ray.Form.gap_nonneg
#print axioms CQC.Ray.Form.gap_ge
#print axioms CQC.Ray.Form.low_le_first
#print axioms CQC.Ray.Form.low_le_second
#print axioms CQC.Ray.Form.det
#print axioms CQC.Ray.Form.lower
#print axioms CQC.Ray.Form.le_low
#print axioms CQC.Ray.Form.low_nonneg
#print axioms CQC.Ray.Form.change
#print axioms CQC.Ray.Form.change_val
#print axioms CQC.Ray.Form.idForm
#print axioms CQC.Ray.Form.id_val
#print axioms CQC.Ray.Form.cost_change
#print axioms CQC.Ray.pow2
#print axioms CQC.Ray.dot
#print axioms CQC.Ray.gram
#print axioms CQC.Ray.mix
#print axioms CQC.Ray.sq
#print axioms CQC.Ray.Certificate
#print axioms CQC.Ray.align
#print axioms CQC.Ray.norm_align
#print axioms CQC.Ray.align_mul
#print axioms CQC.Ray.pow2_scaled
#print axioms CQC.Ray.pow2_conj
#print axioms CQC.Ray.mixed_scaled
#print axioms CQC.Ray.dot_scaled
#print axioms CQC.Ray.square_bound
#print axioms CQC.Ray.Form.diff
#print axioms CQC.Ray.norm_diff
#print axioms CQC.Ray.cost
#print axioms CQC.Ray.spread
#print axioms CQC.Ray.cost_nonneg
#print axioms CQC.Ray.cost_eq
#print axioms CQC.Ray.cost_change
#print axioms CQC.Ray.Realization
#print axioms CQC.Ray.frame_bound
#print axioms CQC.Ray.one_cost
#print axioms CQC.Ray.two_cost
#print axioms CQC.Ray.columns
#print axioms CQC.Ray.columns_val
#print axioms CQC.Ray.columns_pos
#print axioms CQC.Ray.rotate_pair
#print axioms CQC.Ray.column_loss
#print axioms CQC.Ray.sum_loss
#print axioms CQC.Ray.localForm
#print axioms CQC.Ray.binary_gain
#print axioms CQC.Ray.flatten
#print axioms CQC.Ray.BinaryData
#print axioms CQC.Ray.BinaryData.τ
#print axioms CQC.Ray.BinaryData.measured
#print axioms CQC.Ray.BinaryData.forms
#print axioms CQC.Ray.BinaryData.gapBits
#print axioms CQC.Ray.crossedTerm
#print axioms CQC.Ray.gain_ineq
#print axioms CQC.Ray.data_ineq
#print axioms CQC.Ray.crossed_only
#print axioms CQC.Ray.corrected_bound
#print axioms CQC.Ray.vec
#print axioms CQC.Ray.joint
#print axioms CQC.Ray.bil
#print axioms CQC.Ray.subform
#print axioms CQC.Ray.vec_pow
#print axioms CQC.Ray.vec_sq
#print axioms CQC.Ray.vec_sub
#print axioms CQC.Ray.combine
#print axioms CQC.Ray.bil_change
#print axioms CQC.Ray.subform_val
#print axioms CQC.Ray.subform_change
#print axioms CQC.Ray.joint_change
#print axioms CQC.Ray.Resolution
#print axioms CQC.Ray.Resolution.mass
#print axioms CQC.Ray.weighted
#print axioms CQC.Ray.realize
#print axioms CQC.Ray.Grid
#print axioms CQC.Ray.firstGrid
#print axioms CQC.Ray.otherGrid
#print axioms CQC.Ray.row
#print axioms CQC.Ray.row_positive
#print axioms CQC.Ray.row_expansion
#print axioms CQC.Ray.rows_sum
#print axioms CQC.Ray.first_resolution
#print axioms CQC.Ray.swap_grid
#print axioms CQC.Ray.other_resolution
#print axioms CQC.Ray.normalized_grid
#print axioms CQC.Ray.Form.det_pos
#print axioms CQC.Ray.Form.triangular
#print axioms CQC.Ray.whiten
#print axioms CQC.Ray.arbitrary_pair
#print axioms CQC.Ray.factor
#print axioms CQC.Ray.factor_pos
#print axioms CQC.Ray.equal_factor
#print axioms CQC.Ray.first_factor
#print axioms CQC.Ray.second_factor
#print axioms CQC.Ray.GridCertificate
#print axioms CQC.Ray.grid_cost
#print axioms CQC.Ray.raw_test
#print axioms CQC.Ray.normalized_test
#print axioms CQC.Ray.plane
#print axioms CQC.Ray.direction
#print axioms CQC.Ray.ellipse
#print axioms CQC.Ray.by_values
#print axioms CQC.Ray.plane_gram
#print axioms CQC.Ray.rayTriple
#print axioms CQC.Ray.first_ray
#print axioms CQC.Ray.swapped_direction
#print axioms CQC.Ray.other_ray
#print axioms CQC.Ray.reflect
#print axioms CQC.Ray.ray_cost
#print axioms CQC.Ray.attains
