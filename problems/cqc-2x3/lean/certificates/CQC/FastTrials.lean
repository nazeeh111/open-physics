import CQC.HorizontalProbe
import CQC.ProbeSplit
import CQC.ParsedDisk

/-!
Pass from the faster integer implementation of the horizontal tests
to precisely the same node of a recorded disk decision. There are two
interfaces. A shared contact already has its costs. A general parsed
direction may have an independent contact at every leaf.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Vertical.Horizontal
open Concrete.Fragments
set_option maxHeartbeats 4000000
set_option maxRecDepth 131072

namespace Sweep.Contact

noncomputable def linearTree (r : Entry) (m : Cell.Memo) (c : Cell Ticket) (i : I) : Test :=
  Cell.rec (motive := fun _ => I → Test)
    (fun t u => .single (m.seed.ready && Fast.check t.probe
      (if t.order = m.order then m.frame else m.seed.tight t.order) u))
    (fun a b _ _ u => .single (Refined.evaluate r true (.first a b) I.zeroOne I.zeroOne u m))
    (fun a b _ _ u => .single (Refined.evaluate r true (.second a b) I.zeroOne I.zeroOne u m))
    (fun _ _ x y u => .both (x u.firstHalf) (y u.lastHalf)) c i

theorem linearTree_eq (r : Entry) (m : Cell.Memo) (c : Cell Ticket) (i : I) :
    linearTree r m c i = tree r m c i := by
  induction c generalizing i with
  | leaf t =>
    change Test.single (m.seed.ready && Fast.check t.probe
      (if t.order = m.order then m.frame else m.seed.tight t.order) i) = _
    rw [Fast.check_eq]
    rfl
  | first _ _ _ _ | second _ _ _ _ => rfl
  | line a b x y =>
    change Test.both (linearTree r m a i.firstHalf) (linearTree r m b i.lastHalf) = _
    rw [x,y]
    rfl

noncomputable def quick (r : Entry) (s : String) (q : Table) : Test :=
  Option.casesOn (motive := fun _ => Test) (Input.read s) (.single false) fun c =>
    let d := seed r
    let m := if d.forced then zeroJ else d.X*(d.h*q.w+d.q)-d.p
    let f : Frame := ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,q,d.forced⟩
    linearTree r ⟨d,c.hint,f⟩ c (I.sym unit)

theorem quick_eq (r : Entry) (s : String) (q : Table) :
    quick r s q = inspect r s q := by
  delta quick inspect
  cases Input.read s with
  | none => rfl
  | some c => exact linearTree_eq r _ c _

theorem checked {r : Entry} {s : String} {q : Table} {bits : List Bool}
    (h : (quick r s q).checked bits) : (inspect r s q).checked bits := by
  rwa [quick_eq] at h

end Sweep.Contact

namespace Concrete.Fragments.Parsed
open Sweep

noncomputable def trial (r : Entry) (rev tight : Bool) (t : Ticket) (a b u : I) : Bool :=
  let d := choose r rev (J.xVar a) (J.yVar b) (r.leaf a b)
  d.ready && Fast.check t.probe (if tight then d.tight t.order else d.build t.order) u

theorem ordinary (r : Entry) (rev : Bool) :
    trial r rev false = (fun t a b => piece r rev t (J.xVar a) (J.yVar b) (r.leaf a b)) := by
  funext t a b u
  rw [trial,Fast.check_eq]
  rfl

theorem refined (r : Entry) (rev : Bool) :
    trial r rev true = (fun t a b => Refined.branch r rev t (J.xVar a) (J.yVar b) (r.leaf a b)) := by
  funext t a b u
  rw [trial,Fast.check_eq]
  rfl

noncomputable def fastOne (r : Entry) (rev : Bool) (d : One) : Test :=
  Option.casesOn (motive := fun _ => Test) d.2 (.single false) fun c =>
    diskTree (trial r rev d.1) c I.zeroOne I.zeroOne (I.sym unit)

theorem fastOne_eq (r : Entry) (rev : Bool) (d : One) :
    fastOne r rev d = evaluate r rev d := by
  rcases d with ⟨f,c⟩
  cases c with
  | none => rfl
  | some cell =>
    change diskTree (trial r rev f) cell I.zeroOne I.zeroOne (I.sym unit) = _
    cases f with
    | false => rw [ordinary]; rfl
    | true => rw [refined]; rfl

noncomputable def quick (r : Entry) (p : Pair) : Test :=
  .both (fastOne r true p.1) (Option.casesOn (motive := fun _ => Test) p.2
    (.single (decide (r.kind = .tail))) (fastOne r false))

theorem quick_eq (r : Entry) (p : Pair) : quick r p = tests r p := by
  have h : fastOne r false = evaluate r false := funext (fastOne_eq r false)
  rw [quick,tests,h,fastOne_eq]

theorem checked {r : Entry} {p : Pair} {bits : List Bool}
    (h : (quick r p).checked bits) : (tests r p).checked bits := by
  rwa [quick_eq] at h

end Concrete.Fragments.Parsed
end CQC.Cover.Boxes.Recorded
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.linearTree_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.quick_eq
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.checked
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.ordinary
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.refined
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.fastOne_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.quick_eq
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Fragments.Parsed.checked
