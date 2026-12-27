import CQC.WeylPattern

/-! A trace table may be re-used at any integer multiplier. Pack its
length, coefficients and indices once, and prove the equality before
the final cancellation. -/
noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Packed

structure PackedRow where
  length : ℕ
  column : ℤ
  keys : ℕ
  deriving DecidableEq

def Pattern.packed (p : Pattern) : PackedRow :=
  ⟨p.terms.length, factor width p.terms, indexes width p.terms⟩

def PackedRow.weighted (p : PackedRow) (m : ℤ) :=
  outerBatch 1 p.length (m*p.column) 0 p.keys

theorem Pattern.packet_eq (p : Pattern) (m : ℤ) :
    p.packet m = p.packed.weighted m := by
  simp [packet,packed,PackedRow.weighted,array,factor,indexes]

def descriptors (z : InstanceList) : List PackedRow := z.map (fun x => x.1.packed)

def rebuild : List PackedRow → List ℤ → Batch
  | p :: ps, m :: ms => (p.weighted m).merge (rebuild ps ms)
  | _, _ => .void 0

theorem rebuild_eq (z : InstanceList) :
    bundle z = rebuild (descriptors z) (z.map Prod.snd) := by
  induction z with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p,m⟩ := a
    change (p.packet m).merge (bundle l) = (p.packed.weighted m).merge
      (rebuild (descriptors l) (l.map Prod.snd))
    rw [ih,Pattern.packet_eq]

theorem check_rebuilt {z : InstanceList} {q : Plan} {r : Batch} {ps : List PackedRow}
    (hd : descriptors z = ps) (h : q.accepts ((rebuild ps (z.map Prod.snd)).merge r) = true) :
    q.accepts ((bundle z).merge r) = true := by
  rw [rebuild_eq,hd]
  exact h

end CQC.Cover.Weyl.Rectangle
