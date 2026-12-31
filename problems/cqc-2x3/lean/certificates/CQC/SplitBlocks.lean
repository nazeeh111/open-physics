import CQC.ActiveMatrix

/-! Check the admissibility condition and the two matrix sizes in separate
kernel invocations. The terminal join rewrites the whole tree to the same
Boolean matrix test as before. -/
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments
open CQC.Cover.Grid Output

def splitLeaf (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) : Test :=
  let q := prepareB (fun i => ⟨L.p i⟩) ⟨L.x⟩ ⟨L.z⟩
    (curveD L.x s.nx) (curveE L.x s.nx) (curveD L.z s.nz) (curveE L.z s.nz)
    (fun i j => ⟨active r L false i j⟩) (fun i j => ⟨active r L true i j⟩)
  .both (.single (decide (Scaling.allowB r L = true ∧ Enclose.valid L.x ∧ Enclose.valid L.z)))
    (.both (.single (passes (fun i j => (leftB q i j).jet) s.low))
           (.single (passes (fun i j => (rightB q i j).jet) s.high)))

theorem splitLeaf_eq (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) :
    (splitLeaf r s L).run = sparseLeaf r s L := by
  by_cases h : Scaling.allowB r L = true ∧ Enclose.valid L.x ∧ Enclose.valid L.z
  · simp only [splitLeaf, Test.run, sparseLeaf, if_pos h, decide_eq_true h, Bool.true_and]
  · simp only [splitLeaf, Test.run, sparseLeaf, if_neg h, decide_eq_false h, Bool.false_and]

def splitCuts (r : Entry) : Cuts (Enclose.Steps 5 9) → I → I → Test
  | .leaf s, a, b => splitLeaf r s (r.leaf a b)
  | .first l h, a, b => .both (splitCuts r l a.firstHalf b) (splitCuts r h a.lastHalf b)
  | .second l h, a, b => .both (splitCuts r l a b.firstHalf) (splitCuts r h a b.lastHalf)

theorem splitCuts_eq (r : Entry) (c : Cuts (Enclose.Steps 5 9)) (a b : I) :
    (splitCuts r c a b).run =
      (matrixTree (fun s u v => sparseLeaf r s (r.leaf u v)) c a b).run := by
  induction c generalizing a b with
  | leaf s => exact splitLeaf_eq r s (r.leaf a b)
  | first l h hl hh | second l h hl hh =>
    rw [splitCuts, matrixTree, Test.run, Test.run, hl, hh]

def blocks (r : Entry) (w : Enclose.Words.Input) : Test :=
  splitCuts r (Enclose.Words.cuts 5 9 w w.tree) I.zeroOne I.zeroOne

theorem of_blocks (i : Address) (h : (Index.entry i).kind = .bounded)
    (ok : (blocks (Index.entry i) (Enclose.Words.Archive.input i)).checked []) :
    MatrixExecution.run i = true := by
  apply of_bounded i h
  rw [Test.root, blocks, splitCuts_eq] at ok
  exact ok

end CQC.Cover.Boxes.Recorded.Concrete.Fragments
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.splitLeaf_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.splitCuts_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.of_blocks
