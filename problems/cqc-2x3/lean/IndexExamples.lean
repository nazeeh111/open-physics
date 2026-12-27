import CQC.VisitIndex

namespace CQC.Cover.Boxes.Recorded.Index

theorem empty : complete (n := 0) [[],[]] = true := by decide +kernel
theorem repeated : complete (n := 3) [[2,0],[],[2,2,1]] = true := by decide +kernel
theorem omitted : complete (n := 3) [[2,0],[],[2,2,0]] = false := by decide +kernel

theorem example_rows (P : Nat → Prop) :
    (∀ i : Fin 3, P (2*i.val)) ↔
    ∀ s ∈ [[4,0],[],[4,4,2]], ∀ r ∈ s, P r :=
  visits (route := ([[4,0],[],[4,4,2]] : List (List Nat))) (row := id)
    (table := fun i : Fin 3 => 2*i.val) repeated rfl P

#print axioms bit
#print axioms listed
#print axioms visits
#print axioms empty
#print axioms repeated
#print axioms omitted
#print axioms example_rows
end CQC.Cover.Boxes.Recorded.Index
