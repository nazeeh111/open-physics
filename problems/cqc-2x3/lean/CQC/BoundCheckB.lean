import CQC.BoundLeaf
import CQC.BoundB

/-! A bounded-system leaf has one curvature expansion for each
readout and the two compressed matrix tests. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

def runB (r : Entry) (s : Steps 5 9) (L : Leaf) : Bool :=
  if h : Scaling.allowB r L = true ∧ valid L.x ∧ valid L.z then
    let x := first r L
    let z := second r L
    testB (prepareB (param r L) x z
      (alongD x s.nx (first_nonneg r L) h.2.1) (alongE x s.nx (first_nonneg r L) h.2.1)
      (alongD z s.nz (second_nonneg r L) h.2.2) (alongE z s.nz (second_nonneg r L) h.2.2)
      (boundedAtom r L h.1 false) (boundedAtom r L h.1 true)) s.low s.high
  else false

variable {r : Entry} (hc : corners r = true) (hk : r.kind = .bounded)
include hc hk

theorem runB_ok (s : Steps 5 9) (L : Leaf) (h : runB r s L = true)
    (t : Sample r L) : r.Matrices t.u t.v := by
  rw [runB] at h
  split at h
  next g =>
    let x := first r L
    let z := second r L
    have hm := prepareB_at (V := zone r L) t (param r L) x z
      (alongD x s.nx (first_nonneg r L) g.2.1) (alongE x s.nx (first_nonneg r L) g.2.1)
      (alongD z s.nz (second_nonneg r L) g.2.2) (alongE z s.nz (second_nonneg r L) g.2.2)
      (boundedAtom r L g.1 false) (boundedAtom r L g.1 true) (r.boundedAtom t.u t.v)
      (base_bounded hc hk t.belongs.hu t.belongs.hv) rfl rfl rfl rfl rfl rfl
    rw [Entry.Matrices,hk]
    exact passB hm h
  cases h

theorem bounded_checked {tree : Cuts (Steps 5 9)}
    (ht : tree.verify (fun p a b => runB r p (r.leaf a b)) = true) :
    r.Throughout Entry.Matrices :=
  byCuts (test := runB r) (runB_ok hc hk) ht

end CQC.Cover.Boxes.Enclose
