import CQC.DirectionTable
import CQC.RowChecks

/-! Both numerical tables are now fixed. The result of reading the tables
is a Boolean with no state or measurement as input. The implications
below do not assume the soundness of a generator or an execution. -/
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Application

abbrev Address := RowChecks.Address

def directions (i : Address) : Sweep.PairProof :=
  let d := Sweep.Archive.input i
  ⟨⟨d.1.1, d.1.2⟩, d.2.map fun f => ⟨f.1, f.2⟩⟩

def row (i : Address) : Bool := RowChecks.test directions i

def passed : Bool := RowChecks.passed directions

theorem exact_tests : passed = true ↔
    ∀ i, Enclose.Words.test (Index.entry i) (Enclose.Words.Archive.input i) = true ∧
      (directions i).run (Index.entry i) = true := by
  simp only [passed, RowChecks.passed_iff, MatrixExecution.correct, RowChecks.disk]

theorem all_rows : passed = true ↔ ∀ i, row i = true := by
  simp only [passed, RowChecks.passed_iff, row, RowChecks.test, Bool.and_eq_true]

theorem rejected (i : Address) (h : row i = false) : passed = false := by
  cases e : passed with
  | false => rfl
  | true =>
    have hi := all_rows.mp e i
    rw [h] at hi
    cases hi

theorem verified (i : Address) (h : row i = true) : (Index.entry i).Verified :=
  RowChecks.verified (d := directions) i h

theorem tiles (h : passed = true) : TileConditions :=
  RowChecks.tiles (d := directions) h

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.exact_tests
#print axioms CQC.Cover.Boxes.Recorded.Concrete.all_rows
#print axioms CQC.Cover.Boxes.Recorded.Concrete.rejected
#print axioms CQC.Cover.Boxes.Recorded.Concrete.verified
#print axioms CQC.Cover.Boxes.Recorded.Concrete.tiles
