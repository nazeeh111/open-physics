import CQC.DirectionTable
import CQC.VisitOrder
import CQC.DiskCollection

/-! Verification at chosen indices of the complete disk table.
The list need not be a prefix of the itinerary. Each success includes
the record, the text of its directions and their two precision flags. -/

namespace CQC.Cover.Boxes.Recorded.Sweep.Ordered

abbrev Address := Fin 1753

def pair (i : Address) : PairProof :=
  let d := Archive.input i
  ⟨⟨d.1.1, d.1.2⟩, d.2.map fun f => ⟨f.1, f.2⟩⟩

def checked (i : Address) : Bool := (pair i).run (Index.entry i)

def selected (indices : List Address) : Bool := indices.all checked

theorem at_index {indices : List Address} (h : selected indices = true)
    {i : Address} (hi : i ∈ indices) : (pair i).run (Index.entry i) = true :=
  List.all_eq_true.mp h i hi

/-- Independent successful lists can be concatenated, in any order. -/
theorem join {xs ys : List Address} (hx : selected xs = true)
    (hy : selected ys = true) : selected (xs ++ ys) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rcases List.mem_append.mp hi with ha|hb
  · exact at_index hx ha
  exact at_index hy hb

/-- Exact remaining condition after the specified addresses have passed. -/
theorem remaining {indices : List Address} (h : selected indices = true) :
    (∀ i, (pair i).run (Index.entry i) = true) ↔
      ∀ i, i ∉ indices → (pair i).run (Index.entry i) = true := by
  refine ⟨fun hall i _ => hall i,fun rest i => ?_⟩
  by_cases hi : i ∈ indices
  · exact at_index h hi
  exact rest i hi

theorem supports {indices : List Address} (h : selected indices = true)
    {i : Address} (hi : i ∈ indices)
    (rows : (Index.entry i).kind = .unrestricted → Fifth.twoRows (Index.entry i) = true) :
    (Index.entry i).Throughout Entry.Supports :=
  PairProof.valid rows (at_index h hi)

end CQC.Cover.Boxes.Recorded.Sweep.Ordered
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Ordered.at_index
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Ordered.join
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Ordered.remaining
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Ordered.supports
