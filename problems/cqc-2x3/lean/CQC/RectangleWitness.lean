import CQC.ClosedEntry
import CQC.BoundRoute
import CQC.DiskRead

/-! A numerical input for one rectangle. The two subdivision trees
may be different. Every entry is checked at each visit and a
missing lookup rejects the whole list. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded
open CQC.Cover.Application

/-- A vertical line certificate, a typed cell decomposition, or its checked
text representation. The two orders can use unrelated subdivisions. -/
inductive DiskPlan where
  | lines (p : Sweep.Certificate)
  | cells (front back : Sweep.Cell CQC.Cover.Vertical.Arithmetic.Ticket)
  | text (front back : String)

def DiskPlan.verify (r : Entry) : DiskPlan → Bool
  | .lines p => Sweep.verify r p
  | .cells f b =>
    Sweep.Cell.cached r true b &&
      (if r.kind = .tail then true else Sweep.Cell.cached r false f)
  | .text f b =>
    Sweep.Input.check r true b &&
      (if r.kind = .tail then true else Sweep.Input.check r false f)

theorem DiskPlan.supports {r : Entry} {p : DiskPlan}
    (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : DiskPlan.verify r p = true) : r.Throughout Entry.Supports := by
  cases p with
  | lines p => exact Sweep.supports rows (p := p) h
  | cells f b =>
    simp only [DiskPlan.verify,Bool.and_eq_true,Sweep.Cell.cached_eq] at h
    refine Sweep.Cell.supports (front := f) (back := b) rows h.1 ?_
    intro ht
    simpa only [if_neg ht] using h.2
  | text f b =>
    rw [DiskPlan.verify,Bool.and_eq_true] at h
    refine Sweep.Input.supports (front := f) (back := b) rows h.1 ?_
    intro ht
    simpa only [if_neg ht] using h.2

structure Witness where
  matrices : Enclose.Recipe
  disk : DiskPlan

namespace Witness

def test (r : Entry) (w : Witness) :=
  Enclose.check r w.matrices && DiskPlan.verify r w.disk

def present (r : Entry) : Option Witness → Bool
  | none => false
  | some w => test r w

def accepts (L : List Visit) (lookup : Entry → Option Witness) : Bool :=
  L.all fun s => s.entries.all fun r => present r (lookup r)

theorem tested {L : List Visit} {lookup : Entry → Option Witness}
    (h : accepts L lookup = true) {s : Visit} (hs : s ∈ L)
    {r : Entry} (hr : r ∈ s.entries) : ∃ w, lookup r = some w ∧ test r w = true := by
  simp only [accepts,List.all_eq_true] at h
  have ht := h s hs r hr
  cases hw : lookup r with
  | none => rw [hw,present] at ht; cases ht
  | some w =>
    rw [hw,present] at ht
    exact ⟨w,rfl,ht⟩

theorem sufficient {r : Entry} {w : Witness} (hc : corners r = true)
    (hn : numerical r = true) (he : extra r = true) (hw : frame r = true)
    (h : test r w = true) : r.Verified := by
  rw [test,Bool.and_eq_true] at h
  apply Entry.verified_two hc hn he hw (Enclose.check_ok hc h.1)
  refine DiskPlan.supports ?_ h.2
  intro hk
  rwa [numerical,if_pos hk] at hn

theorem complete {L : List Visit} (shape : L.map Visit.slice = Geometry.strips)
    (hc : ∀ s ∈ L, ∀ r ∈ s.entries, corners r = true)
    (hn : ∀ s ∈ L, ∀ r ∈ s.entries, numerical r = true)
    (he : ∀ s ∈ L, ∀ r ∈ s.entries, extra r = true)
    (hf : ∀ s ∈ L, ∀ r ∈ s.entries, frame r = true)
    {lookup : Entry → Option Witness} (h : accepts L lookup = true) :
    TileConditions := by
  refine tile_conditions shape ?_
  intro s hs r hr
  obtain ⟨w,_,ht⟩ := tested h hs hr
  exact sufficient (hc s hs r hr) (hn s hs r hr) (he s hs r hr) (hf s hs r hr) ht

theorem reject_missing {L : List Visit} {lookup : Entry → Option Witness}
    {s : Visit} (hs : s ∈ L) {r : Entry} (hr : r ∈ s.entries) (hm : lookup r = none) :
    accepts L lookup = false := by
  cases h : accepts L lookup with
  | false => rfl
  | true =>
    obtain ⟨_,he,_⟩ := tested h hs hr
    rw [hm] at he
    cases he

end Witness
end CQC.Cover.Boxes.Recorded
