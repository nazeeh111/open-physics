import CQC.HorizontalSigns

/-! Evaluate the same interval recurrence using natural numerators.
The signed accumulators store both positive and negative parts. Equality
with the original checker holds even for a failed certificate. -/
noncomputable section
namespace CQC.Cover.Vertical.Horizontal.Fast
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

structure Register where
  left : Segment
  right : Segment
  p : Segment
  q : Segment
  f : Segment
  k : Balance
  d : Balance
  w : Balance
  dx : Segment

noncomputable def Register.put (r : Register) : Acc I :=
  ⟨r.left.put,r.right.put,r.p.put,r.q.put,r.f.put,r.k.put,r.d.put,r.w.put,r.dx.put⟩

noncomputable def initial : Register :=
  let z := Segment.point 0
  let o := Segment.point 8796093022208
  ⟨o,o,o,o,z,Balance.zero,Balance.zero,Balance.zero,z⟩

noncomputable def advance (s t : Segment) (n : ℕ) (h : Register) : Register :=
  let a := s.mul h.left
  let b := t.mul h.right
  let m := Segment.fraction 1 (2*n+3)
  let c := Segment.fraction 79 100
  let v := s.plus t
  let k := (h.p.plus h.q).mul (Segment.fraction 1 (n+2))
  let z := (c.mul (Segment.fraction (n+1) 1)).mul h.right
  ⟨a,b,(v.mul h.p).plus b,(v.mul h.q).plus a,(v.mul h.f).plus h.p,
    h.k.plus (Balance.delta k (c.mul h.right) m),
    h.d.plus (Balance.delta h.q (c.mul h.right) m),
    h.w.plus (Balance.delta h.p z m), h.dx.plus (h.f.mul m)⟩

noncomputable def roll (s t : Segment) (n : ℕ) : Register :=
  Nat.rec (motive := fun _ => Register) initial (advance s t) n

theorem advance_eq (s t : Segment) (n : ℕ) (h : Register) :
    (advance s t n h).put = step s.put t.put n h.put := by
  simp only [Register.put,advance,step,Segment.mul_eq,Segment.plus_eq,
    Balance.plus_eq,Balance.delta_eq,Segment.fraction_eq _ _ (by omega : 0 < 2*n+3),
    Segment.fraction_eq _ _ (by omega : 0 < n+2),
    Segment.fraction_eq _ _ (by decide : 0 < 100),
    Segment.fraction_eq _ _ (by decide : 0 < 1)]

theorem roll_eq (s t : Segment) (n : ℕ) :
    (roll s t n).put = eval s.put t.put n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (advance s t n (roll s t n)).put = step _ _ _ _
    rw [advance_eq, ih]

/-- The fallback makes the comparison literal even on invalid strips.
On the nonnegative inputs both signed endpoints are reconstructed. -/
noncomputable def table (x y : ℤ) (n : ℕ) : Acc I :=
  if 0 ≤ x ∧ 0 ≤ y then (roll (Segment.point x.toNat) (Segment.point y.toNat) n).put
  else eval (I.point x) (I.point y) n

theorem table_eq (x y : ℤ) (n : ℕ) : table x y n = eval (I.point x) (I.point y) n := by
  unfold table
  split
  next h => rw [roll_eq,Segment.point_eq,Segment.point_eq, Int.toNat_of_nonneg h.1,
    Int.toNat_of_nonneg h.2]
  rfl

noncomputable def endpoint (d : Strip) (center : Acc I) (a : ℤ) :=
  let x := I.point a
  let t := I.point d.pivot
  let r := table a d.pivot d.order
  let slope := center.w + (x-I.point d.center)*center.dx
  decide (0 ≤ (slope-d.lowerI x).lo) &&
    decide (0 ≤ (d.upperI x-t*(r.w-r.k)).lo)

noncomputable def valid (d : Strip) : Bool :=
  let r := table d.center d.pivot d.order
  decide (0 ≤ d.lo) && decide (0 ≤ d.center) && decide (0 ≤ d.pivot) &&
    endpoint d r d.lo && endpoint d r d.hi

theorem valid_eq (d : Strip) : valid d = d.valid := by
  simp only [valid,Strip.valid,endpoint,Strip.endpoint,table_eq]

theorem support {d : Strip} (ok : valid d = true) {w : ℝ}
    (ha : val d.lo ≤ w) (hb : w ≤ val d.hi) :
    Minorant w (d.lower w) (d.upper w) :=
  d.sound ((valid_eq d).symm.trans ok) ha hb

end CQC.Cover.Vertical.Horizontal.Fast
#print axioms CQC.Cover.Vertical.Horizontal.Fast.advance_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.roll_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.table_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.valid_eq
#print axioms CQC.Cover.Vertical.Horizontal.Fast.support
