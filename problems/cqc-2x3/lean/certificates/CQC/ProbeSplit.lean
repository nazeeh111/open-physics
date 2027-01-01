import CQC.ContactCheckpoint
import CQC.RowParts

/-!
Divide a contact test along horizontal cuts only. At every such cut
the original memo, including all rounding intervals, is passed to both
children. All other constructors keep their whole original test.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Sweep.Contact
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Boxes.Recorded.Concrete.Fragments

noncomputable def tree (r : Entry) (m : Cell.Memo) (c : Cell Ticket) (i : I) : Test :=
  Cell.rec (motive := fun _ => I → Test)
    (fun t u => .single (Refined.evaluate r true (.leaf t) I.zeroOne I.zeroOne u m))
    (fun a b _ _ u => .single (Refined.evaluate r true (.first a b) I.zeroOne I.zeroOne u m))
    (fun a b _ _ u => .single (Refined.evaluate r true (.second a b) I.zeroOne I.zeroOne u m))
    (fun _ _ x y u => .both (x u.firstHalf) (y u.lastHalf)) c i

theorem tree_eq (r : Entry) (m : Cell.Memo) (c : Cell Ticket) (i : I) :
    (tree r m c i).run = Refined.evaluate r true c I.zeroOne I.zeroOne i m := by
  induction c generalizing i with
  | leaf _ | first _ _ _ _ | second _ _ _ _ => rfl
  | line a b x y =>
    change ((tree r m a i.firstHalf).run && (tree r m b i.lastHalf).run) = _
    rw [x, y]
    rfl

noncomputable def inspect (r : Entry) (s : String) (q : Table) : Test :=
  Option.casesOn (motive := fun _ => Test) (Input.read s) (.single false) fun c =>
    let d := seed r
    let m := if d.forced then zeroJ else d.X*(d.h*q.w+d.q)-d.p
    let f : Frame := ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,q,d.forced⟩
    tree r ⟨d,c.hint,f⟩ c (I.sym unit)

theorem recover (r : Entry) (s : String) (q : Table) :
    (inspect r s q).run = reading r s q := by
  delta inspect reading
  cases Input.read s with
  | none => rfl
  | some c => exact tree_eq r _ c _

theorem of_checked {r : Entry} {s : String} {q : Table}
    (h : (inspect r s q).checked []) : reading r s q = true := by
  rw [Test.root, recover] at h
  exact h

theorem empty (r : Entry) (q : Table) :
    (inspect r "" q).run = false := by rfl

end CQC.Cover.Boxes.Recorded.Sweep.Contact
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.tree_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.recover
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.of_checked
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.empty
