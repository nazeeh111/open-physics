import CQC.LaneJet
import CQC.GainCheckpoint

/-!
Transport all three projections of the original series. Every step uses
the literal order of the grid operations. Verification returns an equality
of the original blocks, including every retained remainder field.
-/
noncomputable section
namespace CQC.Cover.Grid.Lanes
open CQC.Cover.Packed
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

open CQC.Cover.Vertical.Arithmetic

private theorem preserve {α β : Type} (rel : α → β → Prop)
    (f : ℕ → α → α) (g : ℕ → β → β)
    (step : ∀ j a b, rel a b → rel (f j a) (g j b))
    (i n : ℕ) (a : α) (b : β) (h : rel a b) :
    rel (Motion.block f i a n) (Motion.block g i b n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step (i+n) _ _ ih


structure Forward where
  left : Word
  right : Word
  p : Word
  q : Word
  two : Word
  second : Word
  dx : Word
  f : Word
  m : Word
  rightW : Word
  pW : Word
  w : Word

namespace Forward

noncomputable def wrap (a : Motion.Forward) : Forward :=
  ⟨Word.wrap a.left,
    Word.wrap a.right,
    Word.wrap a.p,
    Word.wrap a.q,
    Word.wrap a.two,
    Word.wrap a.second,
    Word.wrap a.dx,
    Word.wrap a.f,
    Word.wrap a.m,
    Word.wrap a.rightW,
    Word.wrap a.pW,
    Word.wrap a.w⟩

noncomputable def read (b : Forward) : Motion.Forward :=
  ⟨b.left.extract,
    b.right.extract,
    b.p.extract,
    b.q.extract,
    b.two.extract,
    b.second.extract,
    b.dx.extract,
    b.f.extract,
    b.m.extract,
    b.rightW.extract,
    b.pW.extract,
    b.w.extract⟩

noncomputable def ready (b : Forward) : Bool :=
  b.left.ok &&
  b.right.ok &&
  b.p.ok &&
  b.q.ok &&
  b.two.ok &&
  b.second.ok &&
  b.dx.ok &&
  b.f.ok &&
  b.m.ok &&
  b.rightW.ok &&
  b.pW.ok &&
  b.w.ok

def Related (a : Motion.Forward) (b : Forward) :=
  Tracks a.left b.left ∧
  Tracks a.right b.right ∧
  Tracks a.p b.p ∧
  Tracks a.q b.q ∧
  Tracks a.two b.two ∧
  Tracks a.second b.second ∧
  Tracks a.dx b.dx ∧
  Tracks a.f b.f ∧
  Tracks a.m b.m ∧
  Tracks a.rightW b.rightW ∧
  Tracks a.pW b.pW ∧
  Tracks a.w b.w

noncomputable def tick (s t z : Word) (i : ℕ) (b : Forward) : Forward :=
  ⟨(s.times b.left),
    (t.times b.right),
    (((s.plus t).times b.p).plus (t.times b.right)),
    (((s.plus t).times b.q).plus (s.times b.left)),
    ((z.times b.two).plus ((Word.frac (i+1) 1).times b.left)),
    ((((z.plus t).times b.second).plus ((Word.frac (i+2) 1).times b.q)).plus ((z.times b.two).plus ((Word.frac (i+1) 1).times b.left))),
    (((z.plus t).times b.dx).plus b.p),
    (b.f.plus ((b.second.times (Word.frac 1 (i+2))).times (Word.frac 1 (2*i+3)))),
    (b.m.plus (b.dx.times (Word.frac 1 (2*i+3)))),
    (t.times b.rightW),
    (((z.plus t).times b.pW).plus (t.times b.rightW)),
    (b.w.plus ((b.pW.minus (((Word.frac 79 100).times (Word.frac (i+1) 1)).times b.rightW)).times (Word.frac 1 (2*i+3))))⟩

theorem step {s0 t0 z0 : J} {s t z : Word}
    (hs : Tracks s0 s)     (ht : Tracks t0 t)     (hz : Tracks z0 z)
    (i : ℕ) (a : Motion.Forward) (b : Forward) (h : Related a b) :
    Related (Motion.forward s0 t0 z0 i a) (tick s t z i b) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  exact ⟨(Tracks.times hs h0),
    (Tracks.times ht h1),
    (Tracks.plus (Tracks.times (Tracks.plus hs ht) h2) (Tracks.times ht h1)),
    (Tracks.plus (Tracks.times (Tracks.plus hs ht) h3) (Tracks.times hs h0)),
    (Tracks.plus (Tracks.times hz h4) (Tracks.times (fraction (i+1) 1) h0)),
    (Tracks.plus (Tracks.plus (Tracks.times (Tracks.plus hz ht) h5) (Tracks.times (fraction (i+2) 1) h3)) (Tracks.plus (Tracks.times hz h4) (Tracks.times (fraction (i+1) 1) h0))),
    (Tracks.plus (Tracks.times (Tracks.plus hz ht) h6) h2),
    (Tracks.plus h7 (Tracks.times (Tracks.times h5 (fraction 1 (i+2))) (fraction 1 (2*i+3)))),
    (Tracks.plus h8 (Tracks.times h6 (fraction 1 (2*i+3)))),
    (Tracks.times ht h9),
    (Tracks.plus (Tracks.times (Tracks.plus hz ht) h10) (Tracks.times ht h9)),
    (Tracks.plus h11 (Tracks.times (Tracks.minus h10 (Tracks.times (Tracks.times (fraction 79 100) (fraction (i+1) 1)) h9)) (fraction 1 (2*i+3))))⟩

theorem extract {a : Motion.Forward} {b : Forward} (h : Related a b) (ok : b.ready = true) :
    a = b.read := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  simp only [ready,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩,v7⟩,v8⟩,v9⟩,v10⟩,v11⟩
  unfold read
  rw [h0.extract v0,
    h1.extract v1,
    h2.extract v2,
    h3.extract v3,
    h4.extract v4,
    h5.extract v5,
    h6.extract v6,
    h7.extract v7,
    h8.extract v8,
    h9.extract v9,
    h10.extract v10,
    h11.extract v11]

noncomputable def run (s t z : J) (i n : ℕ) (a : Motion.Forward) : Forward :=
  Motion.block (tick (Word.wrap s) (Word.wrap t) (Word.wrap z)) i (wrap a) n

theorem verify {s t z : J} {i n : ℕ} {a out : Motion.Forward}
    (ok : (run s t z i n a).ready = true ∧
      (run s t z i n a).read.key = out.key) :
    Motion.block (Motion.forward s t z) i a n = out := by
  have start : Related a (wrap a) :=
    ⟨wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _⟩
  have h := preserve Related (Motion.forward s t z) (tick (Word.wrap s) (Word.wrap t) (Word.wrap z))
    (step (wrapped _) (wrapped _) (wrapped _)) i n a (wrap a) start
  exact (extract h ok.1).trans (Motion.Forward.fromKey ok.2)

end Forward

structure Reverse where
  left : Word
  q : Word
  one : Word
  two : Word
  second : Word
  dy : Word
  g : Word
  n : Word
  rightW : Word
  pW : Word
  w : Word

namespace Reverse

noncomputable def wrap (a : Motion.Reverse) : Reverse :=
  ⟨Word.wrap a.left,
    Word.wrap a.q,
    Word.wrap a.one,
    Word.wrap a.two,
    Word.wrap a.second,
    Word.wrap a.dy,
    Word.wrap a.g,
    Word.wrap a.n,
    Word.wrap a.rightW,
    Word.wrap a.pW,
    Word.wrap a.w⟩

noncomputable def read (b : Reverse) : Motion.Reverse :=
  ⟨b.left.extract,
    b.q.extract,
    b.one.extract,
    b.two.extract,
    b.second.extract,
    b.dy.extract,
    b.g.extract,
    b.n.extract,
    b.rightW.extract,
    b.pW.extract,
    b.w.extract⟩

noncomputable def ready (b : Reverse) : Bool :=
  b.left.ok &&
  b.q.ok &&
  b.one.ok &&
  b.two.ok &&
  b.second.ok &&
  b.dy.ok &&
  b.g.ok &&
  b.n.ok &&
  b.rightW.ok &&
  b.pW.ok &&
  b.w.ok

def Related (a : Motion.Reverse) (b : Reverse) :=
  Tracks a.left b.left ∧
  Tracks a.q b.q ∧
  Tracks a.one b.one ∧
  Tracks a.two b.two ∧
  Tracks a.second b.second ∧
  Tracks a.dy b.dy ∧
  Tracks a.g b.g ∧
  Tracks a.n b.n ∧
  Tracks a.rightW b.rightW ∧
  Tracks a.pW b.pW ∧
  Tracks a.w b.w

noncomputable def tick (t z r : Word) (i : ℕ) (b : Reverse) : Reverse :=
  ⟨(t.times b.left),
    (((t.plus z).times b.q).plus (t.times b.left)),
    ((r.times b.one).plus b.left),
    ((r.times b.two).plus ((Word.frac (i+1) 1).times b.left)),
    ((((r.plus z).times b.second).plus ((Word.frac (i+2) 1).times b.q)).plus ((r.times b.two).plus ((Word.frac (i+1) 1).times b.left))),
    ((((z.plus r).times b.dy).plus b.q).plus ((r.times b.one).plus b.left)),
    (b.g.plus (((b.second.times (Word.frac 1 (i+2))).minus ((Word.frac 79 100).times b.two)).times (Word.frac 1 (2*i+3)))),
    (b.n.plus ((b.dy.minus (((Word.frac 79 100).times (Word.frac (i+1) 1)).times b.one)).times (Word.frac 1 (2*i+3)))),
    (r.times b.rightW),
    (((z.plus r).times b.pW).plus (r.times b.rightW)),
    (b.w.plus ((b.pW.minus (((Word.frac 79 100).times (Word.frac (i+1) 1)).times b.rightW)).times (Word.frac 1 (2*i+3))))⟩

theorem step {t0 z0 r0 : J} {t z r : Word}
    (ht : Tracks t0 t)     (hz : Tracks z0 z)     (hr : Tracks r0 r)
    (i : ℕ) (a : Motion.Reverse) (b : Reverse) (h : Related a b) :
    Related (Motion.reverseStep t0 z0 r0 i a) (tick t z r i b) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  exact ⟨(Tracks.times ht h0),
    (Tracks.plus (Tracks.times (Tracks.plus ht hz) h1) (Tracks.times ht h0)),
    (Tracks.plus (Tracks.times hr h2) h0),
    (Tracks.plus (Tracks.times hr h3) (Tracks.times (fraction (i+1) 1) h0)),
    (Tracks.plus (Tracks.plus (Tracks.times (Tracks.plus hr hz) h4) (Tracks.times (fraction (i+2) 1) h1)) (Tracks.plus (Tracks.times hr h3) (Tracks.times (fraction (i+1) 1) h0))),
    (Tracks.plus (Tracks.plus (Tracks.times (Tracks.plus hz hr) h5) h1) (Tracks.plus (Tracks.times hr h2) h0)),
    (Tracks.plus h6 (Tracks.times (Tracks.minus (Tracks.times h4 (fraction 1 (i+2))) (Tracks.times (fraction 79 100) h3)) (fraction 1 (2*i+3)))),
    (Tracks.plus h7 (Tracks.times (Tracks.minus h5 (Tracks.times (Tracks.times (fraction 79 100) (fraction (i+1) 1)) h2)) (fraction 1 (2*i+3)))),
    (Tracks.times hr h8),
    (Tracks.plus (Tracks.times (Tracks.plus hz hr) h9) (Tracks.times hr h8)),
    (Tracks.plus h10 (Tracks.times (Tracks.minus h9 (Tracks.times (Tracks.times (fraction 79 100) (fraction (i+1) 1)) h8)) (fraction 1 (2*i+3))))⟩

theorem extract {a : Motion.Reverse} {b : Reverse} (h : Related a b) (ok : b.ready = true) :
    a = b.read := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  simp only [ready,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩,v7⟩,v8⟩,v9⟩,v10⟩
  unfold read
  rw [h0.extract v0,
    h1.extract v1,
    h2.extract v2,
    h3.extract v3,
    h4.extract v4,
    h5.extract v5,
    h6.extract v6,
    h7.extract v7,
    h8.extract v8,
    h9.extract v9,
    h10.extract v10]

noncomputable def run (t z r : J) (i n : ℕ) (a : Motion.Reverse) : Reverse :=
  Motion.block (tick (Word.wrap t) (Word.wrap z) (Word.wrap r)) i (wrap a) n

theorem verify {t z r : J} {i n : ℕ} {a out : Motion.Reverse}
    (ok : (run t z r i n a).ready = true ∧
      (run t z r i n a).read.key = out.key) :
    Motion.block (Motion.reverseStep t z r) i a n = out := by
  have start : Related a (wrap a) :=
    ⟨wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _⟩
  have h := preserve Related (Motion.reverseStep t z r) (tick (Word.wrap t) (Word.wrap z) (Word.wrap r))
    (step (wrapped _) (wrapped _) (wrapped _)) i n a (wrap a) start
  exact (extract h ok.1).trans (Motion.Reverse.fromKey ok.2)

end Reverse

structure Extra where
  left : Word
  right : Word
  p : Word
  q : Word
  k : Word
  rightW : Word
  pW : Word
  w : Word

namespace Extra

noncomputable def wrap (a : Motion.Extra) : Extra :=
  ⟨Word.wrap a.left,
    Word.wrap a.right,
    Word.wrap a.p,
    Word.wrap a.q,
    Word.wrap a.k,
    Word.wrap a.rightW,
    Word.wrap a.pW,
    Word.wrap a.w⟩

noncomputable def read (b : Extra) : Motion.Extra :=
  ⟨b.left.extract,
    b.right.extract,
    b.p.extract,
    b.q.extract,
    b.k.extract,
    b.rightW.extract,
    b.pW.extract,
    b.w.extract⟩

noncomputable def ready (b : Extra) : Bool :=
  b.left.ok &&
  b.right.ok &&
  b.p.ok &&
  b.q.ok &&
  b.k.ok &&
  b.rightW.ok &&
  b.pW.ok &&
  b.w.ok

def Related (a : Motion.Extra) (b : Extra) :=
  Tracks a.left b.left ∧
  Tracks a.right b.right ∧
  Tracks a.p b.p ∧
  Tracks a.q b.q ∧
  Tracks a.k b.k ∧
  Tracks a.rightW b.rightW ∧
  Tracks a.pW b.pW ∧
  Tracks a.w b.w

noncomputable def tick (t z r : Word) (i : ℕ) (b : Extra) : Extra :=
  ⟨(z.times b.left),
    (t.times b.right),
    (((z.plus t).times b.p).plus (t.times b.right)),
    (((z.plus t).times b.q).plus (z.times b.left)),
    (b.k.plus ((((b.p.plus b.q).times (Word.frac 1 (i+2))).minus ((Word.frac 79 100).times b.right)).times (Word.frac 1 (2*i+3)))),
    (r.times b.rightW),
    (((z.plus r).times b.pW).plus (r.times b.rightW)),
    (b.w.plus ((b.pW.minus (((Word.frac 79 100).times (Word.frac (i+1) 1)).times b.rightW)).times (Word.frac 1 (2*i+3))))⟩

theorem step {t0 z0 r0 : J} {t z r : Word}
    (ht : Tracks t0 t)     (hz : Tracks z0 z)     (hr : Tracks r0 r)
    (i : ℕ) (a : Motion.Extra) (b : Extra) (h : Related a b) :
    Related (Motion.gainStep t0 z0 r0 i a) (tick t z r i b) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  exact ⟨(Tracks.times hz h0),
    (Tracks.times ht h1),
    (Tracks.plus (Tracks.times (Tracks.plus hz ht) h2) (Tracks.times ht h1)),
    (Tracks.plus (Tracks.times (Tracks.plus hz ht) h3) (Tracks.times hz h0)),
    (Tracks.plus h4 (Tracks.times (Tracks.minus (Tracks.times (Tracks.plus h2 h3) (fraction 1 (i+2))) (Tracks.times (fraction 79 100) h1)) (fraction 1 (2*i+3)))),
    (Tracks.times hr h5),
    (Tracks.plus (Tracks.times (Tracks.plus hz hr) h6) (Tracks.times hr h5)),
    (Tracks.plus h7 (Tracks.times (Tracks.minus h6 (Tracks.times (Tracks.times (fraction 79 100) (fraction (i+1) 1)) h5)) (fraction 1 (2*i+3))))⟩

theorem extract {a : Motion.Extra} {b : Extra} (h : Related a b) (ok : b.ready = true) :
    a = b.read := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  simp only [ready,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨v0,v1⟩,v2⟩,v3⟩,v4⟩,v5⟩,v6⟩,v7⟩
  unfold read
  rw [h0.extract v0,
    h1.extract v1,
    h2.extract v2,
    h3.extract v3,
    h4.extract v4,
    h5.extract v5,
    h6.extract v6,
    h7.extract v7]

noncomputable def run (t z r : J) (i n : ℕ) (a : Motion.Extra) : Extra :=
  Motion.block (tick (Word.wrap t) (Word.wrap z) (Word.wrap r)) i (wrap a) n

theorem verify {t z r : J} {i n : ℕ} {a out : Motion.Extra}
    (ok : (run t z r i n a).ready = true ∧
      (run t z r i n a).read.key = out.key) :
    Motion.block (Motion.gainStep t z r) i a n = out := by
  have start : Related a (wrap a) :=
    ⟨wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _,wrapped _⟩
  have h := preserve Related (Motion.gainStep t z r) (tick (Word.wrap t) (Word.wrap z) (Word.wrap r))
    (step (wrapped _) (wrapped _) (wrapped _)) i n a (wrap a) start
  exact (extract h ok.1).trans (Motion.Extra.fromKey ok.2)

end Extra

end CQC.Cover.Grid.Lanes
#print axioms CQC.Cover.Grid.Lanes.Forward.step
#print axioms CQC.Cover.Grid.Lanes.Forward.extract
#print axioms CQC.Cover.Grid.Lanes.Forward.verify
#print axioms CQC.Cover.Grid.Lanes.Reverse.step
#print axioms CQC.Cover.Grid.Lanes.Reverse.extract
#print axioms CQC.Cover.Grid.Lanes.Reverse.verify
#print axioms CQC.Cover.Grid.Lanes.Extra.step
#print axioms CQC.Cover.Grid.Lanes.Extra.extract
#print axioms CQC.Cover.Grid.Lanes.Extra.verify
