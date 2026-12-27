import CQC.DiskCells

/-! A frame contains all sums at the contact point. A split of the
horizontal interval leaves that point unchanged. Reuse the frame if
the order also agrees. The equivalence holds for arbitrary trees,
including switches of truncation order at arbitrary leaves. -/

namespace CQC.Cover.Boxes.Recorded.Sweep.Cell

open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

structure Memo where
  seed : Seed
  order : ℕ
  frame : Frame

def hint : Cell Ticket → ℕ
  | .leaf t => t.order
  | .first l _ | .second l _ | .line l _ => hint l

def make (r : Entry) (rev : Bool) (a b : I) (n : ℕ) : Memo :=
  let d := choose r rev (J.xVar a) (J.yVar b) (r.leaf a b)
  ⟨d,n,d.build n⟩

def evaluate (r : Entry) (rev : Bool) : Cell Ticket → I → I → I → Memo → Bool
  | .leaf t, _, _, i, m =>
    m.seed.ready && t.probe.check
      (if t.order = m.order then m.frame else m.seed.build t.order) i
  | .first l h, a, b, i, _ =>
    evaluate r rev l a.firstHalf b i (make r rev a.firstHalf b l.hint) &&
    evaluate r rev h a.lastHalf b i (make r rev a.lastHalf b h.hint)
  | .second l h, a, b, i, _ =>
    evaluate r rev l a b.firstHalf i (make r rev a b.firstHalf l.hint) &&
    evaluate r rev h a b.lastHalf i (make r rev a b.lastHalf h.hint)
  | .line l h, a, b, i, m =>
    evaluate r rev l a b i.firstHalf m && evaluate r rev h a b i.lastHalf m

theorem evaluate_eq (r : Entry) (rev : Bool) (c : Cell Ticket) (a b i : I) (n : ℕ) :
    evaluate r rev c a b i (make r rev a b n) =
      c.run (fun t x y => piece r rev t (J.xVar x) (J.yVar y) (r.leaf x y)) a b i := by
  induction c generalizing a b i n with
  | leaf t =>
    by_cases e : t.order = n
    · subst n
      simp only [evaluate,make,↓reduceIte,run,piece,Ticket.applies,Arithmetic.test]
    · simp only [evaluate,make,e,↓reduceIte,run,piece,Ticket.applies,Arithmetic.test]
  | first l h hl hh | second l h hl hh | line l h hl hh =>
    rw [evaluate,run,hl,hh]

def cached (r : Entry) (rev : Bool) (c : Cell Ticket) :=
  evaluate r rev c I.zeroOne I.zeroOne (I.sym unit)
    (make r rev I.zeroOne I.zeroOne c.hint)

theorem cached_eq (r : Entry) (rev : Bool) (c : Cell Ticket) :
    cached r rev c = test r rev c :=
  evaluate_eq r rev c _ _ _ _

end CQC.Cover.Boxes.Recorded.Sweep.Cell
