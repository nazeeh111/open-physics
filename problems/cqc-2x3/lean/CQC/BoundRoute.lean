import CQC.BoundCheckB
import CQC.BoundCheckU
import CQC.BoundCheckT

/-! A single interface for checking the two matrix tests on
each recorded rectangle. The tests examine the real data carried
by each specific entry, including its trial order. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded

inductive Recipe where
  | bounded (tree : Cuts (Steps 5 9))
  | tail (tree : Cuts (Steps 4 6))
  | unrestricted (tree : Cuts (Steps 5 8))

def check (r : Entry) : Recipe → Bool
  | .bounded tree => decide (r.kind = .bounded) &&
      tree.verify (fun p a b => runB r p (r.leaf a b))
  | .tail tree => decide (r.kind = .tail) &&
      tree.verify (fun p a b => runT r p (r.leaf a b))
  | .unrestricted tree => decide (r.kind = .unrestricted) &&
      tree.verify (fun p a b => runU r p (r.leaf a b))

theorem check_ok {r : Entry} {recipe : Recipe} (hc : corners r = true)
    (h : check r recipe = true) : r.Throughout Entry.Matrices := by
  cases recipe with
  | bounded _ =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact bounded_checked hc h.1 h.2
  | tail _ =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact tail_checked h.1 h.2
  | unrestricted _ =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact unrestricted_checked hc h.1 h.2

def Checked (L : List Visit) :=
  ∀ s ∈ L, ∀ r ∈ s.entries, ∃ p, check r p = true

theorem throughout {L : List Visit}
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true) (h : Checked L) :
    Across L Entry.Matrices := by
  intro s hs r hr
  obtain ⟨_,hv⟩ := h s hs r hr
  exact check_ok (hc s hs r hr) hv

theorem remaining {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (hn : ∀ s ∈ L, ∀ r ∈ s.entries, numerical r = true)
    (he : ∀ s ∈ L, ∀ r ∈ s.entries, Recorded.extra r = true)
    (hw : ∀ s ∈ L, ∀ r ∈ s.entries, frame r = true)
    (hm : Checked L) (hs : Across L Entry.Supports) : Application.TileConditions :=
  two_tests shape hc hn he hw (throughout hc hm) hs

end CQC.Cover.Boxes.Enclose
