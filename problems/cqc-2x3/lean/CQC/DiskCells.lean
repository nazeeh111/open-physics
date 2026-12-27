import CQC.DiskCover

/-! Subdivision of the three free coordinates in an arbitrary order.
For instance, refining the rectangle near one horizontal contact need not
duplicate the proof of an earlier interval away from that contact. -/
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.Vertical.Arithmetic

inductive Cell (α : Type) where
  | leaf (witness : α)
  | first (left right : Cell α)
  | second (left right : Cell α)
  | line (left right : Cell α)

namespace Cell
variable {α : Type}

def run (p : α → I → I → I → Bool) : Cell α → I → I → I → Bool
  | .leaf t, a, b, i => p t a b i
  | .first l r, a, b, i => run p l a.firstHalf b i && run p r a.lastHalf b i
  | .second l r, a, b, i => run p l a b.firstHalf i && run p r a b.lastHalf i
  | .line l r, a, b, i => run p l a b i.firstHalf && run p r a b i.lastHalf

theorem sound {p : α → I → I → I → Bool} {c : Cell α} {a b i : I} {u v x : ℝ}
    (h : c.run p a b i = true) (ha : a.Has u) (hb : b.Has v) (hi : i.Has x) :
    ∃ t e f j, p t e f j = true ∧ e.Has u ∧ f.Has v ∧ j.Has x := by
  induction c generalizing a b i with
  | leaf tag => exact ⟨tag,a,b,i,h,ha,hb,hi⟩
  | first l r hl hr =>
    rw [run,Bool.and_eq_true] at h
    exact ha.halves.elim (fun e => hl h.1 e hb hi) (fun e => hr h.2 e hb hi)
  | second l r hl hr =>
    rw [run,Bool.and_eq_true] at h
    exact hb.halves.elim (fun e => hl h.1 ha e hi) (fun e => hr h.2 ha e hi)
  | line l r hl hr =>
    rw [run,Bool.and_eq_true] at h
    exact hi.halves.elim (hl h.1 ha hb) (hr h.2 ha hb)

def test (r : Entry) (rev : Bool) (c : Cell Ticket) : Bool :=
  c.run (fun t a b => piece r rev t (J.xVar a) (J.yVar b) (r.leaf a b))
    I.zeroOne I.zeroOne (I.sym unit)

variable {r : Entry} {rev : Bool} {c : Cell Ticket}

theorem checked (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (ok : test r rev c = true) :
    r.Throughout (fun e u v => Covers (shape e rev u v)) := by
  intro u hu v hv hx hz hd x y hy
  have h0 : I.zeroOne.Has u := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hu
  have h1 : I.zeroOne.Has v := by simpa only [I.zeroOne,I.Has,val_zero,val_unit,Set.mem_Icc] using hv
  have h2 : (I.sym unit).Has x := by
    apply I.has_sym
    rw [val_unit]
    apply (sq_le_sq₀ (abs_nonneg x) zero_le_one).mp
    rw [sq_abs,one_pow]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hy.le
  unfold test at ok
  obtain ⟨t,a,b,i,ht,ha,hb,hi⟩ := sound ok h0 h1 h2
  obtain ⟨w,hw,ha',hb',hi'⟩ := J.coordinates ha hb hi
  exact piece_ok rows rev t _ _ _ i ht u v w x y hv ha' hb'
    (r.leaf_ok hw ha' hb') hi hi' hx hz hd hy

theorem supports {front back : Cell Ticket}
    (rows : r.kind = .unrestricted → Fifth.twoRows r = true)
    (hb : test r true back = true) (hf : r.kind ≠ .tail → test r false front = true) :
    r.Throughout Entry.Supports := by
  intro u hu v hv hx hz hd
  exact (covers_iff r u v).mpr ⟨checked rows hb u hu v hv hx hz hd,
    fun h => checked rows (hf h) u hu v hv hx hz hd⟩

end Cell
end CQC.Cover.Boxes.Recorded.Sweep
