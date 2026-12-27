import CQC.BoundLeaf
import CQC.BoundFree

/-! The two-order unrestricted system. The expansion orders for
the forward and reverse occurrences of W are independent. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

def runU (r : Entry) (s : Steps 5 8) (L : Leaf) : Bool :=
  if h : common r L ∧ valid L.z ∧ joint L.x L.z then
    let x := first r L
    let z := second r L
    testU (prepareU (param r L) x z
      (alongD x s.nx (first_nonneg r L) h.1.2.1) (alongE x s.nx (first_nonneg r L) h.1.2.1)
      (alongD z s.nz (second_nonneg r L) h.2.1) (alongE z s.nz (second_nonneg r L) h.2.1)
      (alongW x z s.nw h.2.2) (alongW z x s.nr h.1.2.2)
      (mixed r L h.1.1) (freeAtom r L h.1.1 false) (freeAtom r L h.1.1 true))
      x s.low s.high
  else false

variable {r : Entry} (hc : corners r = true) (hk : r.kind = .unrestricted)
include hc hk

set_option maxHeartbeats 600000 in
theorem runU_ok (s : Steps 5 8) (L : Leaf) (h : runU r s L = true)
    (t : Sample r L) : r.Matrices t.u t.v := by
  rw [runU] at h
  split at h
  next g =>
    let x := first r L
    let z := second r L
    have hm := prepareU_at (V := zone r L) t (param r L) x z
      (alongD x s.nx (first_nonneg r L) g.1.2.1) (alongE x s.nx (first_nonneg r L) g.1.2.1)
      (alongD z s.nz (second_nonneg r L) g.2.1) (alongE z s.nz (second_nonneg r L) g.2.1)
      (alongW x z s.nw g.2.2) (alongW z x s.nr g.1.2.2)
      (mixed r L g.1.1) (freeAtom r L g.1.1 false) (freeAtom r L g.1.1 true)
      (r.freeAtom t.u t.v) t.belongs.hx (base_unrestricted hc hk t.belongs.hu t.belongs.hv)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hp := passU (V := zone r L) (x := x) (t := t)
      (s := s.low) (l := s.high) hm h
    rw [Entry.Matrices,hk]
    exact hp
  cases h

theorem unrestricted_checked {tree : Cuts (Steps 5 8)}
    (ht : tree.verify (fun p a b => runU r p (r.leaf a b)) = true) :
    r.Throughout Entry.Matrices :=
  byCuts (test := runU r) (runU_ok hc hk) ht

end CQC.Cover.Boxes.Enclose
