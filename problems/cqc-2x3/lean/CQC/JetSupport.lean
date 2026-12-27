import CQC.JetPivots
import CQC.TileLeaves
import CQC.FifthPivots
import CQC.CornerTable

/-! Active comparison weights and admissible rescalings. A
comparison absent at all four corners has zero contribution at
every point of the tile. It imposes no condition on a pivot. -/
namespace CQC.Cover.Boxes.Recorded.Scaling
open CQC.Cover.Grid CQC.Cover.Packed Fixed

abbrev Label := BoundedLabel × Bool

def place (i : Label) := 2*(indexBounded i.1).val+(if i.2 then 0 else 1)

def emptyB (r : Entry) (i : Label) :=
  Mode.four (fun n => decide (word 64 r.bank (4*place i+n) = 0))

def emptyF (r : Entry) (i : FreeLabel) :=
  Mode.four (fun n => decide (word 128 r.bank (4*(indexFree i).val+n) = 0))

def along (r : Entry) (f : Bool) := if f then r.region.left else r.region.low
def endAt (r : Entry) (f : Bool) := if f then r.region.right else r.region.high
def variableAt (L : Leaf) (f : Bool) := if f then L.x else L.z
def safe (r : Entry) (L : Leaf) (f : Bool) (p : Switch) :=
  p.safe (along r f) (endAt r f) (variableAt L f)
def factor (r : Entry) (L : Leaf) (f : Bool) (p : Switch) :=
  p.jet (along r f) (variableAt L f)

def allowB (r : Entry) (L : Leaf) : Bool :=
  decide (∀ i : Label, emptyB r i = true ∨
    (safe r L i.2 (first i.1) = true ∧ safe r L (!i.2) (second i.1) = true))

def allowF (r : Entry) (L : Leaf) : Bool :=
  decide (∀ i : FreeLabel, emptyF r i = true ∨ safe r L false (freeSwitch i) = true)

noncomputable section

variable {r : Entry} {L : Leaf} {u v : ℝ} {w : Point}

structure At (r : Entry) (L : Leaf) (u v : ℝ) (w : Point) : Prop extends Leaf.Contains L r u v w where
  hu : u ∈ Set.Icc (0:ℝ) 1
  hv : v ∈ Set.Icc (0:ℝ) 1
  hx : 0 < r.x u
  hxz : r.x u ≤ r.z v
  hd : (r.x u)^2 + (r.z v)^2 < 1

theorem At.z_pos (h : At r L u v w) : 0 < r.z v := h.hx.trans_le h.hxz

theorem At.z_lt (h : At r L u v w) : r.z v < 1 := by
  nlinarith only [h.hd,sq_nonneg (r.x u),sq_nonneg (r.z v-1)]

theorem At.x_lt (h : At r L u v w) : r.x u < 1 := h.hxz.trans_lt h.z_lt

theorem At.x_band (h : At r L u v w) :
    Geometry.coord r.region.left ≤ r.x u ∧ r.x u ≤ Geometry.coord r.region.right := by
  have e := Switch.mono r.dimensions.1.le
  rw [Entry.x,axis]
  have he := sub_nonneg.mpr e
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.hu.1 he),by
    linarith only [mul_le_of_le_one_left he h.hu.2]⟩

theorem At.scale {d e : ℝ} {q : Pivot d e} {p : Switch} {f : Bool}
    (h : At r L u v w) (hs : p.Realizes q) (ht : safe r L f p = true) :
    (factor r L f p).Has w (q.factor (if f then r.x u else r.z v)) := by
  cases f
  · have hb := Fifth.InBand.band r h.hv
    exact Switch.enclosure hs h.inside h.z hb.lo hb.hi ht
  exact Switch.enclosure hs h.inside h.x h.x_band.1 h.x_band.2 ht

theorem missingB {i : Label} (he : emptyB r i = true) (u v : ℝ) : r.boundedMix u v i = 0 := by
  simp only [emptyB,Mode.four,Bool.and_eq_true,decide_eq_true_eq,Nat.add_zero] at he
  change scalar r.bank (place i) u v = 0
  simp [scalar,unsigned,interpolate,he.1.1.1,he.1.1.2,he.1.2,he.2]

theorem missingF {i : FreeLabel} (he : emptyF r i = true) (u v : ℝ) :
    r.freeMix u v i = ⟨0,0,0⟩ := by
  simp only [emptyF,Mode.four,Bool.and_eq_true,decide_eq_true_eq,Nat.add_zero] at he
  dsimp only [Entry.freeMix,triple]
  rw [he.1.1.1,he.1.1.2,he.1.2,he.2]
  have zero : readWeight 0 = ⟨0,0,0⟩ := by
    simp [readWeight,magnitude,negative,word]
  simp [zero,Weight.blend,interpolate]

end
end CQC.Cover.Boxes.Recorded.Scaling
