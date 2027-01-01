import CQC.RowParts
import CQC.SeriesCheckpoint

/-!
A tail plan can cut either base variable several times. The path
only proposes an input. A concrete proof must identify the node of
the original computation, including both pivot orders and the ranges.
A path past a leaf cannot establish a successful test.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.TailPlan
open CQC.Cover.Grid CQC.Cover.Grid.Series.Checkpoint Fragments

abbrev Plan := Enclose.Steps 4 6

noncomputable def branch (c : Cuts Plan) (d : Bool) : Cuts Plan :=
  Cuts.casesOn (motive := fun _ => Cuts Plan) c
    Cuts.leaf (fun x y => if d then y else x) (fun x y => if d then y else x)

noncomputable def select (w : Enclose.Words.Input) (bits : List Bool) : Plan :=
  let fallback : Plan := ⟨0,0,0,0,fun _ _ => [],fun _ _ => []⟩
  Cuts.casesOn (motive := fun _ => Plan)
    (bits.foldl branch (Enclose.Words.cuts 4 6 w w.tree))
    id (fun _ _ => fallback) (fun _ _ => fallback)

noncomputable def plugged (e : Entry) (p : Plan) (L : Leaf) (w : J) : Bool :=
  if Enclose.common e L then
    Output.testT (Output.prepareT (Output.columns L.p (Output.values e.kind.width L.p)) ⟨L.x⟩ ⟨L.z⟩
      (Output.curveD L.x p.nx) (Output.curveE L.x p.nx) ⟨w⟩
      ⟨Scaling.mixedValue e L⟩ (Stored.read (Output.atom (Scaling.free e L false)))
      (Stored.read (Output.atom (Scaling.free e L true)))) p.low p.high
  else false

theorem substitute (e : Entry) (p : Plan) (L : Leaf)
    (s t : J) (n : ℕ) (h : L.z*L.z=s ∧ L.x*L.x=t ∧ p.nr=n) :
    Output.runT e p L = plugged e p L (Series.wJet s t n) := by
  unfold Output.runT Output.curveW plugged
  rw [h.1,h.2.1,h.2.2]

theorem at_node {e : Entry} {p : Plan} {L : Leaf}
    {s t : J} {n : ℕ} {root : Test} {bits : List Bool} {w : J}
    (node : root.atPath bits = Test.single (Output.runT e p L))
    (params : L.z*L.z=s ∧ L.x*L.x=t ∧ p.nr=n)
    (series : Series.wJet s t n = w)
    (pass : plugged e p L w = true) : root.checked bits := by
  rw [Test.checked, node, Test.run, substitute e p L s t n params, series, pass]

theorem finish (i : Address) (e : Entry) (h : Index.entry i = e)
    (ok : (matrix e (Enclose.Words.Archive.input i)).checked []) :
    MatrixExecution.run i = true := by
  rw [Test.root, matrix_eq, ← h] at ok
  exact ok

end CQC.Cover.Boxes.Recorded.Concrete.TailPlan
#print axioms CQC.Cover.Boxes.Recorded.Concrete.TailPlan.substitute
#print axioms CQC.Cover.Boxes.Recorded.Concrete.TailPlan.at_node
#print axioms CQC.Cover.Boxes.Recorded.Concrete.TailPlan.finish
