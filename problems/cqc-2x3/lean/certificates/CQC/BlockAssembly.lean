import CQC.BlockAttachment

/-! Move extension from all seven rows outside concrete reductions.
The matrices can contain arbitrary integer jets. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks
open CQC.Cover.Grid Output

theorem collect {A B : Table (Fin 7)}
    (h0 : ∀ j, A 0 j = B 0 j)
    (h1 : ∀ j, A 1 j = B 1 j)
    (h2 : ∀ j, A 2 j = B 2 j)
    (h3 : ∀ j, A 3 j = B 3 j)
    (h4 : ∀ j, A 4 j = B 4 j)
    (h5 : ∀ j, A 5 j = B 5 j)
    (h6 : ∀ j, A 6 j = B 6 j) :
    A = B := by
  funext i j
  fin_cases i
  · exact h0 j
  · exact h1 j
  · exact h2 j
  · exact h3 j
  · exact h4 j
  · exact h5 j
  · exact h6 j

theorem pack {r : Entry} {w : Enclose.Words.Input} {bs : List Bool}
    {s : Steps} {x z : I} {L : Leaf} {N D : Table (Fin 7)}
    (location : select w bs = some (s,x,z)) (data : r.leaf x z = L)
    (gate : (blocks r w).checked (bs ++ [false]))
    (hN0 : ∀ j, active r L false 0 j = N 0 j)
    (hN1 : ∀ j, active r L false 1 j = N 1 j)
    (hN2 : ∀ j, active r L false 2 j = N 2 j)
    (hN3 : ∀ j, active r L false 3 j = N 3 j)
    (hN4 : ∀ j, active r L false 4 j = N 4 j)
    (hN5 : ∀ j, active r L false 5 j = N 5 j)
    (hN6 : ∀ j, active r L false 6 j = N 6 j)
    (hD0 : ∀ j, active r L true 0 j = D 0 j)
    (hD1 : ∀ j, active r L true 1 j = D 1 j)
    (hD2 : ∀ j, active r L true 2 j = D 2 j)
    (hD3 : ∀ j, active r L true 3 j = D 3 j)
    (hD4 : ∀ j, active r L true 4 j = D 4 j)
    (hD5 : ∀ j, active r L true 5 j = D 5 j)
    (hD6 : ∀ j, active r L true 6 j = D 6 j)
    (small : low L s N D = true) (large : high L s N D = true) :
    (blocks r w).checked bs :=
  attach location data gate (collect hN0 hN1 hN2 hN3 hN4 hN5 hN6)
    (collect hD0 hD1 hD2 hD3 hD4 hD5 hD6) small large

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks.collect
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks.pack
