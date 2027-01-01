import CQC.SplitBlocks

/-! Assemble a bounded leaf by structural facts about the cut path and
two equalities of matrices. The assembly never has to compare a computed
Boolean with a witness through an expansion of the matrix calculation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks
open CQC.Cover.Grid Output

abbrev Steps := Enclose.Steps 5 9
abbrev BlockData := Steps × I × I

noncomputable def atCut : List Bool → Cuts Steps → I → I → Option BlockData :=
  List.rec (motive := fun _ => Cuts Steps → I → I → Option BlockData)
    (fun c a b => Cuts.casesOn (motive := fun _ => Option BlockData) c
      (fun s => some (s,a,b)) (fun _ _ => none) (fun _ _ => none))
    (fun e _ ih c a b => Cuts.casesOn (motive := fun _ => Option BlockData) c (fun _ => none)
      (fun l h => if e then ih h a.lastHalf b else ih l a.firstHalf b)
      (fun l h => if e then ih h a b.lastHalf else ih l a b.firstHalf))

noncomputable def select (w : Enclose.Words.Input) (bs : List Bool) : Option BlockData :=
  atCut bs (Enclose.Words.cuts 5 9 w w.tree) I.zeroOne I.zeroOne

noncomputable def layout (v : Leaf) (s : Steps) (N D : Table (Fin 7)) :=
  prepareB (fun i => ⟨v.p i⟩) ⟨v.x⟩ ⟨v.z⟩
    (curveD v.x s.nx) (curveE v.x s.nx) (curveD v.z s.nz) (curveE v.z s.nz)
    (fun i j => ⟨N i j⟩) (fun i j => ⟨D i j⟩)

noncomputable def low (v : Leaf) (s : Steps) (N D : Table (Fin 7)) :=
  passes (fun i j => (leftB (layout v s N D) i j).jet) s.low
noncomputable def high (v : Leaf) (s : Steps) (N D : Table (Fin 7)) :=
  passes (fun i j => (rightB (layout v s N D) i j).jet) s.high

theorem found (r : Entry) {bs : List Bool} {c : Cuts Steps} {a b x z : I} {s : Steps}
    (h : atCut bs c a b = some (s,x,z)) :
    (splitCuts r c a b).atPath bs = splitLeaf r s (r.leaf x z) := by
  induction bs generalizing c a b with
  | nil =>
    cases c with
    | first _ _ | second _ _ => contradiction
    | leaf t =>
      change some (t,a,b) = some (s,x,z) at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
  | cons e bs ih =>
    cases c with
    | leaf _ => contradiction
    | first l u =>
      cases e
      · exact ih (c := l) (a := a.firstHalf) (b := b) h
      exact ih (c := u) (a := a.lastHalf) (b := b) h
    | second l u =>
      cases e
      · exact ih (c := l) (a := a) (b := b.firstHalf) h
      exact ih (c := u) (a := a) (b := b.lastHalf) h

theorem at_step (t : Test) (bs : List Bool) :
    t.atPath (bs ++ [true]) = (t.atPath bs).child true := by
  simp only [Test.atPath,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem attach {r : Entry} {w : Enclose.Words.Input} {bs : List Bool}
    {s : Steps} {x z : I} {L : Leaf} {N D : Table (Fin 7)}
    (location : select w bs = some (s,x,z)) (data : r.leaf x z = L)
    (gate : (blocks r w).checked (bs ++ [false]))
    (hn : active r L false = N) (hd : active r L true = D)
    (small : low L s N D = true) (large : high L s N D = true) :
    (blocks r w).checked bs := by
  apply Test.join _ _ gate
  have h : (blocks r w).atPath bs = splitLeaf r s L := by
    rw [← data]
    exact found r location
  unfold Test.checked
  rw [at_step,h]
  change (low L s (active r L false) (active r L true) &&
    high L s (active r L false) (active r L true)) = true
  rw [hn,hd]
  exact Bool.and_eq_true_iff.mpr ⟨small,large⟩

end CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks

#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks.found
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks.at_step
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Blocks.attach
