import CQC.FirstRow
import CQC.AddressU01At0011
import CQC.DiskPairU01_0011

/-! The record immediately above the first rectangle has a different
address and uses different disk strings. Check the complete stored
pair, including both precision flags, before invoking the disk proof. -/
namespace CQC.Cover.Boxes.Recorded.Concrete.Next
open Enclose.Words.AtU01_0011 Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem disk_input : directions address = pairU01_0011 := rfl

theorem disk_ok : RowChecks.disk directions address = true := by
  rw [RowChecks.disk, record_eq, disk_input]
  exact pairU01_0011_ok

theorem matrix_ok : MatrixExecution.run address = true := by
  rw [MatrixExecution.correct]
  exact success

theorem row_ok : row address = true := by
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨matrix_ok, disk_ok⟩

theorem distinct : address ≠ Enclose.Words.AtU01_0001.address := by
  decide +kernel

theorem remaining : passed = true ↔
    ∀ i, i ≠ Enclose.Words.AtU01_0001.address → i ≠ address → row i = true := by
  rw [First.remaining]
  refine ⟨fun h i hi _ => h i hi, fun h i hi => ?_⟩
  by_cases e : i = address
  · exact e.symm ▸ row_ok
  exact h i hi e

end CQC.Cover.Boxes.Recorded.Concrete.Next
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.disk_input
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.disk_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.matrix_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.row_ok
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.distinct
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Next.remaining
