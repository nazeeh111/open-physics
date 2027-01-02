import CQC.ActiveMatrix

/-! The selected labels are known to be present. At a zero entry of
the comparison matrix skip both the leaf weight and the rescaling.
The shortcut equality uses the exact-zero rule of Grid.J.times. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse
open CQC.Cover.Grid Scaling
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

noncomputable def contribution (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) (k : Label) : J :=
  let u := swap k.2 i
  let v := swap k.2 j
  let m := matrixB k.1 d u v
  if m = 0 then 0
  else
    let a := factor r L k.2 (first k.1)
    let b := factor r L (!k.2) (second k.1)
    let g := (scaleAtJ a b u).times (scaleAtJ a b v)
    (L.unsigned (place k)).times ((J.fraction m 10000000000000).times g)

theorem agrees (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7)
    (k : Label) (h : k ∈ present r) :
    contribution r L d i j k = boundedPart r L d i j k := by
  have e := (Finset.mem_filter.mp h).2
  simp only [contribution,boundedPart,cell,e,Bool.false_eq_true,if_false]
  split
  · simp [J.times]
  rfl

noncomputable def total (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) :=
  ∑ k ∈ present r, contribution r L d i j k

theorem exact_total (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) :
    total r L d i j = active r L d i j :=
  Finset.sum_congr rfl (agrees r L d i j)

theorem row {r : Entry} {L : Leaf} {d : Bool} {i : Fin 7} {b : Fin 7 → J}
    (h : ∀ j, total r L d i j = b j) : ∀ j, active r L d i j = b j :=
  fun j => (exact_total r L d i j).symm.trans (h j)

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.agrees
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.exact_total
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Sparse.row
