import CQC.SmallRegion

/-! Type checks and boundary cases for the small square. The
unconditional physical statement bounds the trace polynomial. The
last implication identifies the outstanding ten inputs. -/
noncomputable section
namespace CQC.Small.Audit
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Physical
open CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Application
open scoped Matrix ComplexOrder

example : check 0 = true ∧ check 63 = true :=
  ⟨List.all_eq_true.mp all_cells 0 (List.mem_range.mpr (by decide)),
   List.all_eq_true.mp all_cells 63 (List.mem_range.mpr (by decide))⟩

example : 3*d 0 = 1 := by norm_num [d]

example :
    ∃ a b : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
      Hidden.M (17/20) (-1/5) (1/5) ^ 2 ≤ Hidden.M (17/20) u v *
        (Hidden.M (17/20) (-1/5) (1/5) - (a*(u-(-1/5))+b*(v-1/5))) :=
  local_support (by rw [abs_le]; constructor <;> norm_num)
    (by rw [abs_le]; constructor <;> norm_num)

example (Q R : Setting) (M : Mat AB) (hp : unbiased Q.first R.first) (hi : Interior M)
    (hx : |mean (bornTable Q M)| ≤ 1/5) (hz : |mean (bornTable R M)| ≤ 1/5) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    pairedPrice (redB M) (centeredScore Q M) (centeredScore R M) x z
      (3*d z) (MomentLift.gamma x z) (3*d x) (MomentLift.gamma z x) ≤
      2*Real.log 2 * defect Q R M :=
  reduce_square hp hi hx hz

example (h : SmallChecks) :
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1/5 → Regional (1/4000) x z := square_input h

end CQC.Small.Audit

#print axioms CQC.Small.all_cells
#print axioms CQC.Small.local_support
#print axioms CQC.Small.local_gain
#print axioms CQC.Cover.Physical.Bloch.imaginary_gain
#print axioms CQC.Cover.Physical.Bloch.small_start
#print axioms CQC.Cover.Physical.Bloch.lift_bound
#print axioms CQC.Cover.Physical.Bloch.odd_trial
#print axioms CQC.Cover.Physical.Bloch.entropy_cost
#print axioms CQC.Cover.Physical.Bloch.score_trace_bound
#print axioms CQC.Cover.Physical.Bloch.jordan_charge
#print axioms CQC.Cover.Physical.Bloch.small_order
#print axioms CQC.Cover.Physical.Bloch.reduce_square
#print axioms CQC.Cover.Physical.Bloch.compare_box
#print axioms CQC.Cover.Physical.Bloch.square_from_checks
#print axioms CQC.Cover.Application.square_input
