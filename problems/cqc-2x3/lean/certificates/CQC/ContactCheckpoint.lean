import CQC.DiskCollection

/-!
A checkpoint for all three costs in a refined contact table.
The recurrence also accumulates a derivative and its auxiliary sum.
Neither feeds back into these seven entries. The proof below verifies
that projecting away those two fields commutes with each step.
The last component is the interval power for the discarded tail.
-/
noncomputable section
namespace CQC.Cover.Vertical.Arithmetic.Contact
open CQC.Cover.Grid

abbrev Values := J × J × J × J × J × J × J × I
abbrev Costs := J × J × J

noncomputable def save (a : Acc J) (r : I) : Values :=
  (a.left, a.right, a.p, a.q, a.k, a.d, a.w, r)

noncomputable def restore (v : Values) : Acc J :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, zeroJ, v.2.2.2.2.1, v.2.2.2.2.2.1,
    v.2.2.2.2.2.2.1, zeroJ⟩

noncomputable def state (s t : J) (i : ℕ) : Values :=
  save (eval s t i) (power (I.point (s+t).range.hi) i)

noncomputable def tick (s t : J) (i : ℕ) (v : Values) : Values :=
  save (step s t i (restore v)) (I.point (s+t).range.hi * v.2.2.2.2.2.2.2)

noncomputable def block (s t : J) (i : ℕ) (v : Values) (n : ℕ) : Values :=
  Nat.rec (motive := fun _ => Values) v (fun k w => tick s t (i+k) w) n

noncomputable def close (s t : J) (n : ℕ) (v : Values) : Costs :=
  let a := (s+t).range.hi
  let e := v.2.2.2.2.2.2.2 / I.point (unit-a)
  let b := e * factorI n
  let u := restore v
  (widen u.k b, widen u.d (e*halfI), widen u.w (if halfI.hi ≤ s.range.lo then b else e))

noncomputable def pack (c : Costs) : Table := ⟨c.1,c.2.1,c.2.2⟩

theorem preserves (s t : J) (n : ℕ) (a : Acc J) (r : I) :
    save (step s t n (restore (save a r))) r = save (step s t n a) r := by
  rfl

theorem split (s t : J) (i n : ℕ) :
    state s t (i+n) = block s t i (state s t i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change state s t (i+n+1) = tick s t (i+n) (block s t i (state s t i) n)
    rw [← ih]
    rfl

theorem extend {s t : J} {i n : ℕ} {v w : Values}
    (h : state s t i = v) (next : block s t i v n = w) :
    state s t (i+n) = w := by
  rw [split,h,next]

theorem finish {s t : J} {n : ℕ} {v : Values} (h : state s t n = v) :
    refined s t (s+t).range.hi n = pack (close s t n v) := by
  rw [← h]
  rfl

end CQC.Cover.Vertical.Arithmetic.Contact

namespace CQC.Cover.Boxes.Recorded.Sweep.Contact
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic

noncomputable def amount (s : String) : ℕ :=
  Option.casesOn (motive := fun _ => ℕ) (Input.read s) 0 (fun c => c.hint)

noncomputable def seed (r : Entry) : Seed :=
  choose r true (J.xVar I.zeroOne) (J.yVar I.zeroOne) (r.leaf I.zeroOne I.zeroOne)

noncomputable def reading (r : Entry) (s : String) (q : Table) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (Input.read s) false fun c =>
    let d := seed r
    let m := if d.forced then zeroJ else d.X*(d.h*q.w+d.q)-d.p
    let f : Frame := ⟨d.X,d.Z,d.h,d.q,m,d.polynomial,q,d.forced⟩
    Refined.evaluate r true c I.zeroOne I.zeroOne (I.sym unit) ⟨d,c.hint,f⟩

theorem read (r : Entry) (s : String) :
    Refined.readTest r true s = reading r s (refined (square (seed r).X) (square (seed r).Z)
      (seed r).radius (amount s)) := by
  delta Refined.readTest reading amount
  cases Input.read s <;> rfl

end CQC.Cover.Boxes.Recorded.Sweep.Contact
#print axioms CQC.Cover.Vertical.Arithmetic.Contact.preserves
#print axioms CQC.Cover.Vertical.Arithmetic.Contact.split
#print axioms CQC.Cover.Vertical.Arithmetic.Contact.extend
#print axioms CQC.Cover.Vertical.Arithmetic.Contact.finish
#print axioms CQC.Cover.Boxes.Recorded.Sweep.Contact.read
