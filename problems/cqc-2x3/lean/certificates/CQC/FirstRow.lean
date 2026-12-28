import CQC.ArchiveTable
import CQC.AddressU01At0001

/-! Reconcile a concrete row with the separate matrix and disk proofs.
The projections below refer to both full tables, including the same index. -/
namespace CQC.Cover.Boxes.Recorded.Concrete.First
open Enclose.Words.AtU01_0001 Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 320000000

def backText : String := (directions address).back.text
def frontText : String := ((directions address).front.map Direction.text).getD ""

theorem orientation :
    directions address = ⟨⟨false, backText⟩, some ⟨false, frontText⟩⟩ := rfl

theorem back_pass : Input.check rU01_0001 true backText = true := by
  decide +kernel

theorem front_pass : Input.check rU01_0001 false frontText = true := by
  decide +kernel

theorem disk_ok : RowChecks.disk directions address = true := by
  rw [RowChecks.disk, record_eq, orientation]
  change (Input.check rU01_0001 true backText && Input.check rU01_0001 false frontText) = true
  rw [Bool.and_eq_true]
  exact ⟨back_pass, front_pass⟩

theorem matrix_ok : MatrixExecution.run address = true := by
  rw [MatrixExecution.correct]
  exact success

theorem row_ok : row address = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix_ok, disk_ok⟩

theorem remaining : passed = true ↔ ∀ i, i ≠ address → row i = true := by
  rw [all_rows]
  refine ⟨fun h i _ => h i, fun h i => ?_⟩
  by_cases he : i = address
  · exact he.symm ▸ row_ok
  exact h i he

end CQC.Cover.Boxes.Recorded.Concrete.First
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.orientation
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.back_pass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.front_pass
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.disk_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.matrix_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.row_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.First.remaining
