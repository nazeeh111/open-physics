import Mathlib.Data.List.FinRange
import CQC.DiskCollection
import CQC.MatrixExecution
import CQC.FrameProved
import CQC.ClosedEntry

/-! The matrix recipe is fixed. A disk certificate is supplied at every
address, with its own precision and subdivision for each direction.
The only results used here are theorems about the Boolean tests. -/
namespace CQC.Cover.Boxes.Recorded.RowChecks
open CQC.Cover.Application

abbrev Address := Fin 1753
abbrev Directions := Address → Sweep.PairProof

def disk (d : Directions) (i : Address) : Bool := (d i).run (Index.entry i)

def test (d : Directions) (i : Address) : Bool :=
  MatrixExecution.run i && disk d i

def passed (d : Directions) : Bool := (List.finRange 1753).all (test d)

variable {d : Directions}

theorem passed_iff : passed d = true ↔
    ∀ i, MatrixExecution.run i = true ∧ disk d i = true := by
  simp only [passed,List.all_eq_true,List.mem_finRange,forall_const,test,Bool.and_eq_true]

theorem rejected (i : Address) (h : MatrixExecution.run i = false ∨ disk d i = false) :
    passed d = false := by
  cases e : passed d with
  | false => rfl
  | true =>
    obtain ⟨m,s⟩ := passed_iff.mp e i
    rw [m,s] at h
    simp at h

theorem facts (i : Address) :
    corners (Index.entry i) = true ∧ numerical (Index.entry i) = true ∧
    extra (Index.entry i) = true ∧ frame (Index.entry i) = true :=
  (Index.exactly (fun r => corners r = true ∧ numerical r = true ∧
    extra r = true ∧ frame r = true)).mpr
    (fun s hs r hr => ⟨all_corners s hs r hr,numerical_ok s hs r hr,
      all_extra s hs r hr,all_frame s hs r hr⟩) i

theorem supports (i : Address) (h : disk d i = true) :
    (Index.entry i).Throughout Entry.Supports := by
  refine Sweep.PairProof.valid (p := d i) ?_ h
  intro hk
  have hn := (facts i).2.1
  rwa [numerical,if_pos hk] at hn

theorem verified (i : Address) (h : test d i = true) : (Index.entry i).Verified := by
  rw [test,Bool.and_eq_true] at h
  obtain ⟨m,s⟩ := h
  obtain ⟨hc,hn,he,hf⟩ := facts i
  exact Entry.verified_two hc hn he hf (MatrixExecution.sound i hc m) (supports (d := d) i s)

theorem tiles (h : passed d = true) : TileConditions := by
  apply tile_conditions itinerary_ok
  apply (Index.exactly Entry.Verified).mp
  intro i
  apply verified (d := d) i
  rw [test,Bool.and_eq_true]
  exact passed_iff.mp h i

end CQC.Cover.Boxes.Recorded.RowChecks

#print axioms CQC.Cover.Boxes.Recorded.RowChecks.passed_iff
#print axioms CQC.Cover.Boxes.Recorded.RowChecks.rejected
#print axioms CQC.Cover.Boxes.Recorded.RowChecks.facts
#print axioms CQC.Cover.Boxes.Recorded.RowChecks.supports
#print axioms CQC.Cover.Boxes.Recorded.RowChecks.verified
#print axioms CQC.Cover.Boxes.Recorded.RowChecks.tiles
