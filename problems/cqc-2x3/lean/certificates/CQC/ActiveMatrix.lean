import CQC.RowParts

/-! Pruning zero weights before computing the matrix entries.

A label absent at all corners contributes the zero jet by definition.
The surviving set depends only on the record. We can compute it once
for all the entries of both matrices and every subrectangle.
-/
namespace CQC.Cover.Boxes.Recorded.Concrete.Fragments
open CQC.Cover.Grid Output

def present (r : Entry) : Finset Scaling.Label :=
  Finset.univ.filter (fun k => Scaling.emptyB r k = false)

def active (r : Entry) (L : Leaf) (d : Bool) (i j : Fin 7) :=
  ∑ k ∈ present r, Scaling.boundedPart r L d i j k

theorem active_eq (r : Entry) (L : Leaf) (d : Bool) :
    active r L d = Scaling.bounded r L d := by
  funext i j
  apply Finset.sum_subset (Finset.subset_univ (present r))
  intro k _ hk
  have h : Scaling.emptyB r k = true := by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases e : Scaling.emptyB r k <;> simp_all⟩)
  simp only [Scaling.boundedPart, h, if_true]

def sparseLeaf (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) : Bool :=
  if Scaling.allowB r L = true ∧ Enclose.valid L.x ∧ Enclose.valid L.z then
    let q := prepareB (fun i => ⟨L.p i⟩) ⟨L.x⟩ ⟨L.z⟩
      (curveD L.x s.nx) (curveE L.x s.nx) (curveD L.z s.nz) (curveE L.z s.nz)
      (fun i j => ⟨active r L false i j⟩) (fun i j => ⟨active r L true i j⟩)
    passes (fun i j => (leftB q i j).jet) s.low &&
      passes (fun i j => (rightB q i j).jet) s.high
  else false

theorem sparseLeaf_eq (r : Entry) (s : Enclose.Steps 5 9) (L : Leaf) :
    sparseLeaf r s L = Output.runB r s L := by
  simp only [sparseLeaf, Output.runB, active_eq, atom_eq, columns_eq,
    Output.testB, Output.ok, Stored.test_eq]

def boundedTree (r : Entry) (w : Enclose.Words.Input) : Test :=
  matrixTree (fun s a b => sparseLeaf r s (r.leaf a b))
    (Enclose.Words.cuts 5 9 w w.tree) I.zeroOne I.zeroOne

theorem boundedTree_eq (r : Entry) (w : Enclose.Words.Input) (h : r.kind = .bounded) :
    (boundedTree r w).run = Output.test r w := by
  rw [← matrix_eq]
  simp only [boundedTree, matrix, h, sparseLeaf_eq]

theorem of_bounded (i : Address) (h : (Index.entry i).kind = .bounded)
    (ok : (boundedTree (Index.entry i) (Enclose.Words.Archive.input i)).checked []) :
    MatrixExecution.run i = true := by
  rw [Test.root, boundedTree_eq _ _ h] at ok
  exact ok

end CQC.Cover.Boxes.Recorded.Concrete.Fragments
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.active_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.sparseLeaf_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.boundedTree_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.of_bounded
