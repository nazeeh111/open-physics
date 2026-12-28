import CQC.ArchiveTable

/-! Assemble disjoint parts of the finite calculation.
The endpoints are ordinary naturals and the right endpoint is excluded.
The proof never infers coverage from the number of successful jobs. -/
namespace CQC.Cover.Boxes.Recorded.Concrete

def Segment (lo hi : ℕ) : Prop :=
  ∀ i : Address, lo ≤ i.val → i.val < hi → row i = true

theorem Segment.one (i : Address) (ok : row i = true) : Segment i.val (i.val+1) := by
  intro j h₁ h₂
  have e : i = j := Fin.ext (le_antisymm h₁ (Nat.le_of_lt_succ h₂))
  exact e ▸ ok

theorem Segment.join {lo cut hi : ℕ} (left : Segment lo cut) (right : Segment cut hi) :
    Segment lo hi := by
  intro i hl hr
  by_cases h : i.val < cut
  · exact left i hl h
  exact right i (Nat.le_of_not_lt h) hr

theorem Segment.full : Segment 0 1753 ↔ passed = true := by
  rw [all_rows]
  exact ⟨fun h i => h i (Nat.zero_le _) i.isLt, fun h i _ _ => h i⟩

theorem Segment.pair (i : Address)
    (m : MatrixExecution.run i = true) (d : RowChecks.disk directions i = true) :
    Segment i.val (i.val+1) := by
  apply Segment.one i
  rw [row, RowChecks.test, Bool.and_eq_true]
  exact ⟨m, d⟩

theorem Segment.remaining {lo hi : ℕ} (h : Segment lo hi) :
    passed = true ↔ ∀ i : Address, i.val < lo ∨ hi ≤ i.val → row i = true := by
  rw [all_rows]
  refine ⟨fun a i _ => a i, fun a i => ?_⟩
  by_cases l : i.val < lo
  · exact a i (.inl l)
  by_cases r : i.val < hi
  · exact h i (Nat.le_of_not_lt l) r
  exact a i (.inr (Nat.le_of_not_lt r))

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Segment.one
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Segment.join
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Segment.full
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Segment.pair
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Segment.remaining
