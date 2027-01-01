import CQC.LaneJet
import CQC.ContactCheckpoint

/-!
Projection of both ordinary and refined contact prices. This proof
retains the error interval for the power separately. Its update is
the original interval product, so it does not require positivity.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes.Cost
open CQC.Cover.Vertical.Arithmetic
open CQC.Cover.Vertical.Arithmetic.Contact
set_option maxRecDepth 131072
set_option maxHeartbeats 15000000

structure Running where
  left : Word
  right : Word
  p : Word
  q : Word
  k : Word
  d : Word
  w : Word
  power : I

noncomputable def load (v : Values) : Running :=
  ⟨Word.wrap v.1, Word.wrap v.2.1, Word.wrap v.2.2.1,
    Word.wrap v.2.2.2.1, Word.wrap v.2.2.2.2.1, Word.wrap v.2.2.2.2.2.1,
    Word.wrap v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩

noncomputable def read (u : Running) : Values :=
  (u.left.extract,u.right.extract,u.p.extract,u.q.extract,
   u.k.extract,u.d.extract,u.w.extract,u.power)

noncomputable def ready (u : Running) : Bool :=
  u.left.ok && u.right.ok && u.p.ok && u.q.ok && u.k.ok && u.d.ok && u.w.ok

def Related (v : Values) (u : Running) :=
  Tracks v.1 u.left ∧ Tracks v.2.1 u.right ∧ Tracks v.2.2.1 u.p ∧
  Tracks v.2.2.2.1 u.q ∧ Tracks v.2.2.2.2.1 u.k ∧ Tracks v.2.2.2.2.2.1 u.d ∧
  Tracks v.2.2.2.2.2.2.1 u.w ∧ v.2.2.2.2.2.2.2 = u.power

noncomputable def advance (s t : Word) (r : I) (i : ℕ) (v : Running) : Running :=
  let a := s.times v.left
  let b := t.times v.right
  let c := Word.frac 79 100
  let m := Word.frac 1 (2*i+3)
  let total := s.plus t
  let k := ((v.p.plus v.q).times (Word.frac 1 (i+2))).minus (c.times v.right)
  let d := v.q.minus (c.times v.right)
  let w := v.p.minus ((c.times (Word.frac (i+1) 1)).times v.right)
  ⟨a,b,(total.times v.p).plus b,(total.times v.q).plus a,
   v.k.plus (k.times m),v.d.plus (d.times m),v.w.plus (w.times m),r*v.power⟩

theorem step {s t : J} {x y : Word} (hs : Tracks s x) (ht : Tracks t y)
    (i : ℕ) {v : Values} {u : Running} (h : Related v u) :
    Related (Contact.tick s t i v) (advance x y (I.point (s+t).range.hi) i u) := by
  rcases h with ⟨l,r,p,q,k,d,w,e⟩
  have c := fraction 79 100
  have m := fraction 1 (2*i+3)
  exact ⟨hs.times l,ht.times r, ((hs.plus ht).times p).plus (ht.times r),
    ((hs.plus ht).times q).plus (hs.times l),
    k.plus ((((p.plus q).times (fraction 1 (i+2))).minus (c.times r)).times m),
    d.plus ((q.minus (c.times r)).times m),
    w.plus ((p.minus ((c.times (fraction (i+1) 1)).times r)).times m),
    congrArg (fun z : I => I.point (s+t).range.hi * z) e⟩

noncomputable def run (s t : J) (i : ℕ) (v : Values) (n : ℕ) : Running :=
  Motion.block (advance (Word.wrap s) (Word.wrap t) (I.point (s+t).range.hi)) i (load v) n

theorem correct (s t : J) (i : ℕ) (v : Values) (n : ℕ) :
    Related (Contact.block s t i v n) (run s t i v n) := by
  induction n with
  | zero =>
    exact ⟨wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,rfl⟩
  | succ n ih =>
    exact step (wrapped s) (wrapped t) (i+n) ih

theorem extract {v : Values} {u : Running} (h : Related v u) (pass : ready u = true) :
    v = read u := by
  rcases h with ⟨l,r,p,q,k,d,w,e⟩
  simp only [ready,Bool.and_eq_true] at pass
  rcases pass with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  unfold read
  rw [l.extract h0,r.extract h1,p.extract h2,q.extract h3,k.extract h4,
      d.extract h5,w.extract h6,← e]

theorem verify {s t : J} {i n : ℕ} {v z : Values}
    (h : ready (run s t i v n) = true ∧ read (run s t i v n) = z) :
    Contact.block s t i v n = z :=
  (extract (correct s t i v n) h.1).trans h.2

end CQC.Cover.Grid.Lanes.Cost
#print axioms CQC.Cover.Grid.Lanes.Cost.step
#print axioms CQC.Cover.Grid.Lanes.Cost.correct
#print axioms CQC.Cover.Grid.Lanes.Cost.extract
#print axioms CQC.Cover.Grid.Lanes.Cost.verify
