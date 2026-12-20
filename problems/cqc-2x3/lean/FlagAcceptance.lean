import CQC.FlagAngle
import CQC.FlagArithmetic
import CQC.FlagBoundary
import CQC.FlagConcavity
import CQC.FlagTransfer

/-! Test endpoint probabilities and the closed arithmetic comparison. -/
open CQC.Flag

example : cost (2/5) 0 = 1 := by
  have h : Real.log (2/5) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  simp [cost, mass, h]

example : cost (2/5) 1 = 0 := by
  rw [cost, show mass (2/5) 1 = 1 by norm_num [mass], Real.log_one, zero_div]

example : Arithmetic.endpoint ⟨0,75,2356,1132⟩
    (Arithmetic.makeLine 0 210 13 149) 0 0 = true := by decide +kernel

example : Arithmetic.rows.all Arithmetic.rowOK = true := Arithmetic.angular

example : 4/5 < (1:ℝ)-19833/100000 := by norm_num

example : 0 ≤ Angle.form 0 0 1 0 0 :=
  Angle.throughout (x:=0) (y:=0) le_rfl le_rfl (by norm_num [Angle.form])
    (by norm_num [Angle.form]) (by norm_num [Angle.form])

#print axioms CQC.Flag.Angle.k
#print axioms CQC.Flag.Angle.l
#print axioms CQC.Flag.Angle.d
#print axioms CQC.Flag.Angle.gap_parameter
#print axioms CQC.Flag.Angle.ray_equations
#print axioms CQC.Flag.Angle.reverse_square
#print axioms CQC.Flag.Angle.projection_bound
#print axioms CQC.Flag.Angle.pair_bound
#print axioms CQC.Flag.Angle.form
#print axioms CQC.Flag.Angle.bernstein
#print axioms CQC.Flag.Angle.throughout
#print axioms CQC.Flag.Angle.radial
#print axioms CQC.Flag.Angle.square_lift
#print axioms CQC.Flag.Angle.volume
#print axioms CQC.Flag.Arithmetic.Row
#print axioms CQC.Flag.Arithmetic.rows
#print axioms CQC.Flag.Arithmetic.Line
#print axioms CQC.Flag.Arithmetic.makeLine
#print axioms CQC.Flag.Arithmetic.edges
#print axioms CQC.Flag.Arithmetic.endpoint
#print axioms CQC.Flag.Arithmetic.triple
#print axioms CQC.Flag.Arithmetic.rowOK
#print axioms CQC.Flag.Arithmetic.Fraction
#print axioms CQC.Flag.Arithmetic.primitive
#print axioms CQC.Flag.Arithmetic.area
#print axioms CQC.Flag.Arithmetic.plus
#print axioms CQC.Flag.Arithmetic.total
#print axioms CQC.Flag.Arithmetic.indices
#print axioms CQC.Flag.Arithmetic.count
#print axioms CQC.Flag.Arithmetic.root_bound
#print axioms CQC.Flag.Arithmetic.angular
#print axioms CQC.Flag.Arithmetic.area_pos
#print axioms CQC.Flag.Arithmetic.exact_area
#print axioms CQC.Flag.Arithmetic.conclusion
#print axioms CQC.Flag.Boundary.energy
#print axioms CQC.Flag.Boundary.numerator
#print axioms CQC.Flag.Boundary.energy_pos
#print axioms CQC.Flag.Boundary.cutoff_identity
#print axioms CQC.Flag.Boundary.deficit
#print axioms CQC.Flag.Boundary.endpoint
#print axioms CQC.Flag.Boundary.compact_threshold
#print axioms CQC.Flag.Boundary.nondegenerate
#print axioms CQC.Flag.Boundary.jacobian
#print axioms CQC.Flag.Boundary.area_factor
#print axioms CQC.Flag.mass
#print axioms CQC.Flag.cost
#print axioms CQC.Flag.mass_bounds
#print axioms CQC.Flag.cost_nonneg
#print axioms CQC.Flag.cost_le
#print axioms CQC.Flag.cost_anti
#print axioms CQC.Flag.exp_scale
#print axioms CQC.Flag.scaled_concave
#print axioms CQC.Flag.js_comparison
#print axioms CQC.Flag.sharp_limit
#print axioms CQC.Flag.adding_branch
#print axioms CQC.Flag.mixed_balance
#print axioms CQC.Flag.transfer
#print axioms CQC.Flag.lower_weights
#print axioms CQC.Flag.segment
#print axioms CQC.Flag.chord
#print axioms CQC.Flag.coherence
#print axioms CQC.Flag.excess
#print axioms CQC.Flag.off_diagonal
#print axioms CQC.Flag.example_gap
#print axioms CQC.Flag.example_perturb
#print axioms CQC.Flag.example_compare
