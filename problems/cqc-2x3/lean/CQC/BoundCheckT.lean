import CQC.BoundLeaf
import CQC.BoundTail

/-! The one-order certificate needs only the curvature at x and
the reverse expansion of W. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

def runT (r : Entry) (s : Steps 4 6) (L : Leaf) : Bool :=
  if h : common r L then
    let x := first r L
    let z := second r L
    testT (prepareT (param r L) x z
      (alongD x s.nx (first_nonneg r L) h.2.1) (alongE x s.nx (first_nonneg r L) h.2.1)
      (alongW z x s.nr h.2.2) (mixed r L h.1) (freeAtom r L h.1 false)
      (freeAtom r L h.1 true)) s.low s.high
  else false

variable {r : Entry} (hk : r.kind = .tail)
include hk

theorem runT_ok (s : Steps 4 6) (L : Leaf) (h : runT r s L = true)
    (t : Sample r L) : r.Matrices t.u t.v := by
  rw [runT] at h
  split at h
  next g =>
    let x := first r L
    let z := second r L
    have hm := prepareT_at (V := zone r L) t (param r L) x z
      (alongD x s.nx (first_nonneg r L) g.2.1) (alongE x s.nx (first_nonneg r L) g.2.1)
      (alongW z x s.nr g.2.2) (mixed r L g.1) (freeAtom r L g.1 false)
      (freeAtom r L g.1 true) (r.freeAtom t.u t.v) t.belongs.hx rfl rfl rfl rfl rfl rfl
    rw [Entry.Matrices,hk]
    exact passT hm h
  cases h

theorem tail_checked {tree : Cuts (Steps 4 6)}
    (ht : tree.verify (fun p a b => runT r p (r.leaf a b)) = true) :
    r.Throughout Entry.Matrices :=
  byCuts (test := runT r) (runT_ok hk) ht

end CQC.Cover.Boxes.Enclose
