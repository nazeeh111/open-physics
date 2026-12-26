import CQC.JetMatrix
import CQC.JetInverse

/-! Small reproducible tests of the exact integer operations, including
negative floor division, midpoint ties, a degenerate input and all nine
control matrices. -/
namespace CQC.GridAudit
open CQC.Cover.Grid CQC.Cover.Elimination

example : (I.rat (-1) 3).lo = -2932031007403 ∧
    (I.rat (-1) 3).hi = -2932031007402 := by decide +kernel

example : nearest (-4398046511104) = 0 ∧ nearest 4398046511104 = 1 := by decide +kernel

example : (I.point (-14)).radius = 0 := by decide +kernel

example : (J.integer 0).Safe = false := by decide +kernel
example : (J.integer (-2)).Safe = true := by decide +kernel
example : (J.fromInterval ⟨-unit,unit⟩).Safe = false := by decide +kernel

private def X := J.xVar ⟨-unit,unit⟩
private def Y := J.yVar ⟨-unit,unit⟩

private def M (c : ℤ) : Table (Fin 2) :=
  ![![J.integer c+X*X,X+Y],![X+Y,J.integer 4]]

private def order : Schedule (Fin 2) := fun _ _ =>
  [⟨1,fun _ _ => false⟩,⟨0,fun _ _ => false⟩]

example : passes (M 3) order = true := by decide +kernel
example : passes (M (-1)) order = false := by decide +kernel

private def missing : Schedule (Fin 2) := fun _ _ => [⟨0,fun _ _ => false⟩]
example : passes (M 3) missing = false := by decide +kernel

private def forbidden : Table (Fin 2) :=
  fun _ _ => J.integer 2+J.zVar ⟨-unit,unit⟩
example : passes forbidden order = false := by decide +kernel

end CQC.GridAudit

#print axioms CQC.Cover.Grid.I.Has.mul
#print axioms CQC.Cover.Grid.I.Has.div
#print axioms CQC.Cover.Grid.J.coordinates
#print axioms CQC.Cover.Grid.J.Has.mul
#print axioms CQC.Cover.Grid.J.Has.divide
#print axioms CQC.Cover.Grid.J.Has.inverse
#print axioms CQC.Cover.Grid.J.Has.by_controls
#print axioms CQC.Cover.Elimination.all_entries
#print axioms CQC.Cover.Grid.positive_form
