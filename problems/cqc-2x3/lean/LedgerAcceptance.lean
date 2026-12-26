import CQC.WeylRecords

/-! Tests of the checked cancellations and the trace laws.
The order of the lanes is significant. A single coefficient is changed
in the negative control, with the proposed controls kept fixed. -/
noncomputable section
namespace CQC.Cover.Packed.Controls

def datum (n : ℤ) (label : ℕ) := (cell n label).toNat

def left : Batch := ⟨2,collect width [datum 1 16,datum 2 4096]⟩
def right : Batch := ⟨2,collect width [datum (-1) 256,datum (-2) 16777216]⟩
def changed : Batch := ⟨2,collect width [datum (-1) 256,datum (-3) 16777216]⟩

/- The two pairs have opposite coefficients after sign reflection. Flip the first coordinate on the third lane and the
second on the fourth. Exchange the two middle lanes before adding. -/
def testPlan : Plan := ⟨[2^3 + (2^2)*2^40 + (2^3+1)*2^80 + 2*2^120],[1]⟩

theorem passes : testPlan.proves left right 0 = true := by decide +kernel
theorem rejects : testPlan.proves left changed 0 = false := by decide +kernel
example : testPlan.proves left left 0 = false := by decide +kernel

theorem collected (u : Weyl.Units) (w : Weyl.Coeffs) :
    left.eval (u.functional w) + right.eval (u.functional w) = 0 :=
  testPlan.agreement passes (u.respects w)

end CQC.Cover.Packed.Controls
namespace CQC.Cover.Weyl.Controls

open Letter CQC.Cover.Packed

example : capUnits.first = 5/9 ∧ capUnits.second = 20/7 := ⟨rfl,rfl⟩

example (w : Coeffs) : evaluateTerms capUnits w (traceTerms [] 1) = w.value [T] := by
  rw [trace_eval]
  simp [price]

example (w : Coeffs) : evaluateTerms capUnits w (traceTerms [T,U] 0) = 0 := by
  rw [trace_eval]
  simp

example (w : Coeffs) (h : Hypotheses w) :
    evaluateTerms capUnits w (traceTerms [T,V] 1) = 0 := by
  rw [trace_eval,h.2.2.2,mul_zero]

example : ∀ t : CQC.Cover.Physical.B, band (loc3 t) = t := by decide +kernel

end CQC.Cover.Weyl.Controls

#print axioms CQC.Cover.Packed.Controls.passes
#print axioms CQC.Cover.Packed.Controls.rejects
#print axioms CQC.Cover.Packed.Controls.collected
#print axioms CQC.Cover.Packed.route_preserves
#print axioms CQC.Cover.Packed.cancel_exact
#print axioms CQC.Cover.Packed.matrix_eval
#print axioms CQC.Cover.Packed.Batch.zero
#print axioms CQC.Cover.Weyl.Units.respects
#print axioms CQC.Cover.Weyl.negative_ordinary
#print axioms CQC.Cover.Weyl.negative_local
#print axioms CQC.Cover.Weyl.trace_eval
#print axioms CQC.Cover.Weyl.center_rule
#print axioms CQC.Cover.Weyl.recorded
#print axioms CQC.Cover.Weyl.settle
