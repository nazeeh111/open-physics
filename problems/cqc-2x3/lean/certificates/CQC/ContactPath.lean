import CQC.ProbeSplit

/-! A structural connection from a parsed horizontal leaf to its probe.
The proof of the connection compares tickets, intervals and frames. It
does not ask the kernel to unfold either side of the moving series. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Sweep.Contact
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Boxes.Recorded.Concrete.Fragments

noncomputable def choosePath : List Bool → Cell Ticket → Option Ticket :=
  List.rec (motive := fun _ => Cell Ticket → Option Ticket)
    (fun c => Cell.casesOn (motive := fun _ => Option Ticket) c some
      (fun _ _ => none) (fun _ _ => none) (fun _ _ => none))
    (fun b _ ih c => Cell.casesOn (motive := fun _ => Option Ticket) c
      (fun _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun l r => if b then ih r else ih l))

noncomputable def rangeAt (i : I) (bits : List Bool) : I :=
  bits.foldl (fun j b => if b then j.lastHalf else j.firstHalf) i

noncomputable def lineTicket (s : String) (bits : List Bool) : Option Ticket :=
  (Input.read s).bind (choosePath bits)

noncomputable def contactFrame (r : Entry) (q : Table) : Frame :=
  let d := seed r
  let m := if d.forced then zeroJ else d.X*(d.h*q.w+d.q)-d.p
  ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,q,d.forced⟩

theorem extract {r : Entry} {m : Cell.Memo} {c : Cell Ticket} {i : I}
    {bs : List Bool} {t : Ticket} (atLeaf : choosePath bs c = some t)
    (matchOrder : t.order = m.order)
    (ready : m.seed.ready = true)
    (ok : Probe.check t.probe m.frame (rangeAt i bs) = true) :
    (tree r m c i).checked bs := by
  induction bs generalizing c i with
  | nil =>
    cases c with
    | first _ _ | second _ _ | line _ _ => contradiction
    | leaf z =>
      change some z = some t at atLeaf
      obtain rfl := Option.some.inj atLeaf
      change (m.seed.ready && z.probe.check
        (if z.order = m.order then m.frame else m.seed.tight z.order) i) = true
      rw [if_pos matchOrder]
      exact Bool.and_eq_true_iff.mpr ⟨ready,ok⟩
  | cons b bs ih =>
    cases c with
    | first _ _ | second _ _ | leaf _ => contradiction
    | line l h =>
      cases b
      · exact ih (c := l) (i := i.firstHalf) atLeaf ok
      exact ih (c := h) (i := i.lastHalf) atLeaf ok

/-- All four equalities below are independent of the probe calculation.
The order belongs to the parsed root, even when a path ends on the right. -/
theorem attach {r : Entry} {s : String} {q : Table} {bs : List Bool}
    {p : Probe} {f : Frame} {i : I} {n : ℕ}
    (leaf : lineTicket s bs = some ⟨n,p⟩)
    (matchesRoot : amount s = n)
    (frameAt : contactFrame r q = f)
    (whereAt : rangeAt (I.sym unit) bs = i)
    (ready : (seed r).ready = true)
    (ok : p.check f i = true) : (inspect r s q).checked bs := by
  subst f i n
  unfold lineTicket at leaf
  unfold inspect
  cases h : Input.read s with
  | none => rw [h] at leaf; contradiction
  | some c =>
    rw [h] at leaf
    have hn : amount s = c.hint := by
      unfold amount
      rw [h]
    exact extract (m := ⟨seed r,c.hint,contactFrame r q⟩)
      (c := c) (i := I.sym unit) (bs := bs) (t := ⟨amount s,p⟩) leaf hn ready ok

theorem negative_controls :
    lineTicket "" [] = none ∧
    choosePath [true] (.leaf ⟨0,.rim⟩) = none ∧
    choosePath [false] (.first (.leaf ⟨0,.rim⟩) (.leaf ⟨1,.rim⟩)) = none ∧
    choosePath [true] (.line (.leaf ⟨0,.rim⟩) (.leaf ⟨3,.elementary⟩)) =
      some ⟨3,.elementary⟩ := ⟨rfl,rfl,rfl,rfl⟩

end CQC.Cover.Boxes.Recorded.Sweep.Contact

#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.extract
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.attach
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.negative_controls
