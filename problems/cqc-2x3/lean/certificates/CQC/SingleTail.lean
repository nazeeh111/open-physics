import CQC.RowIntervals

/-!
For a single tail leaf, identify the matrix test before evaluating
any of its power series. Each equality on the input is checked at
the requested address, including the two pivot orders.
-/
namespace CQC.Cover.Boxes.Recorded.Concrete
open CQC.Cover.Grid

theorem single_tail (i : Address) (e : Entry) (p : Enclose.Steps 4 6) (d : Leaf)
    (hi : Index.entry i = e) (hk : e.kind = .tail)
    (hp : Enclose.Words.cuts 4 6 (Enclose.Words.Archive.input i)
      (Enclose.Words.Archive.input i).tree = .leaf p)
    (hd : e.leaf I.zeroOne I.zeroOne = d) :
    MatrixExecution.run i = Output.runT e p d := by
  unfold MatrixExecution.run Output.test
  rw [hi, hk]
  change Output.check e (.tail (Enclose.Words.cuts 4 6 (Enclose.Words.Archive.input i)
    (Enclose.Words.Archive.input i).tree)) = _
  rw [hp]
  simp only [Output.check,hk,decide_true,Bool.true_and,Cuts.verify,Cuts.run,hd]

end CQC.Cover.Boxes.Recorded.Concrete
#print axioms CQC.Cover.Boxes.Recorded.Concrete.single_tail
