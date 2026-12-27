import CQC.DiskProbe
import CQC.DiskBounded
import CQC.DiskUnbounded

/-! An executable sufficient condition for a recorded disk. Each of
the two orders may use its own subdivision, horizontal intervals,
truncation orders, cutoffs and supporting quadratics. -/

namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical CQC.Cover.Vertical.Arithmetic

def choose (r : Entry) (rev : Bool) (X Y : J) (L : Leaf) : Seed :=
  match r.kind with
  | .bounded =>
    if rev then ordinary L.z L.x (two-L.p 0) L.p 30
    else ordinary L.x L.z (L.p 0) L.p 6
  | .tail => backward L (J.point unit) 20
  | .unrestricted =>
    if rev then backward L (two-L.p 0) 43
    else freeSeed r X Y L

def piece (r : Entry) (rev : Bool) (tag : Ticket) (X Y : J) (L : Leaf) (i : I) :=
  tag.applies (choose r rev X Y L) i

variable {r : Entry} {rev : Bool} {t : Ticket} {X Y : J} {L : Leaf} {i : I}
    {u v x y : ℝ} {w : Point}

set_option maxHeartbeats 900000 in
theorem piece_ok (rows : r.kind = .unrestricted → Fifth.twoRows r = true) (rev : Bool) :
    Sound r rev (piece r rev) := by
  intro t X Y L i h u v w x y hv hX hY e hi hu hx hxz hd hy
  have hz := hx.trans_le hxz
  have ht : r.z v < 1 := by
    nlinarith only [hd,sq_nonneg (r.x u),sq_nonneg (r.z v-1)]
  dsimp only [piece,choose] at h
  dsimp only [shape] at hy ⊢
  cases hk : r.kind with
  | bounded =>
    rw [hk] at h hy
    cases rev
    · have k := ordinary_has e e.x e.z (e.p 0) 6
      apply cleared_ok _ _ hz
      exact Ticket.sound (t := t) (i := i) (y := y) h k hi hu hz hy
    have k := ordinary_has e e.z e.x ((two_ok _).sub (e.p 0)) 30
    apply cleared_ok _ _ hx
    exact Ticket.sound (t := t) (i := i) (y := y) h k hi hu hx hy
  | tail =>
    rw [hk] at h hy
    exact Ticket.sound (t := t) (i := i) (y := y) h (tail_has e hx) hi hu hx hy
  | unrestricted =>
    rw [hk] at h hy
    cases rev
    · have k := free_has e hX hY hv (rows hk) hz.le ht
      exact free_transfer hz ht _ _ (Ticket.sound (t := t) (i := i) (y := y) h k hi hu hz hy)
    exact Ticket.sound (t := t) (i := i) (y := y) h (second_has e hx) hi hu hx hy

structure Certificate where
  front : Cuts (Line Ticket)
  back : Cuts (Line Ticket)

def verify (r : Entry) (p : Certificate) :=
  sweep r (piece r true) p.back &&
    (if r.kind = .tail then true else sweep r (piece r false) p.front)

theorem supports {p : Certificate} (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (h : verify r p = true) : r.Throughout Entry.Supports := by
  rw [verify,Bool.and_eq_true] at h
  refine combine (q := piece r false) (left := p.front) (right := p.back)
    (piece_ok rows true) h.1 (fun ht => ⟨piece_ok rows false,?_⟩)
  rw [if_neg ht] at h
  exact h.2

def visit (s : Visit) (c : List Certificate) : Bool :=
  decide (s.entries.length = c.length) &&
    (s.entries.zip c).all (fun p => verify p.1 p.2)

theorem visit_ok {s : Visit} {c : List Certificate} (h : visit s c = true) :
    ∀ e ∈ s.entries, ∃ p, verify e p = true := by
  simp only [visit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro e he
  obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
  have hc : i < c.length := h.1 ▸ hi
  have ha : i < (s.entries.zip c).length := by
    rw [List.length_zip]
    exact lt_min hi hc
  have hb := h.2 _ (List.getElem_mem (l := s.entries.zip c) ha)
  rw [List.getElem_zip] at hb
  subst e
  exact ⟨c[i],hb⟩

theorem across {it : List Visit}
    (num : ∀ s ∈ it, ∀ e ∈ s.entries, numerical e = true)
    (checkedVisits : ∀ s ∈ it, ∃ c, visit s c = true) :
    Across it Entry.Supports := by
  intro s hs e he
  obtain ⟨c,hc⟩ := checkedVisits s hs
  obtain ⟨p,hp⟩ := visit_ok hc e he
  refine supports ?_ hp
  intro h
  have hn := num s hs e he
  rw [numerical,if_pos h] at hn
  exact hn

end CQC.Cover.Boxes.Recorded.Sweep
