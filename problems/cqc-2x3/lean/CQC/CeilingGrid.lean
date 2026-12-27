import CQC.CeilingInput
import CQC.CeilingTensor
import CQC.CeilingSum

/-! Four numerators for the absolute values, with the same
positive factor as the two diagonal entries. The rectangular
test has exactly 3 × 7 integer controls. -/
namespace CQC.Cover.Boxes.Recorded.Limit
open Fifth CQC.Cover.MomentBlock.Corner

def M : Pair := ⟨100000000,100000000⟩
def X (r : Entry) : Pair := ⟨r.region.left,r.region.right⟩
def Z (r : Entry) : Pair := ⟨r.region.low,r.region.high⟩

def ordinary (r : Entry) (i : ℕ) := grid M (fun n => extend M (F r n i))
def zeroth (r : Entry) := grid M (fun n => extend M (G r n))
def first (r : Entry) := grid M (fun n k => extend M (A r n) k - extend (Z r) (G r n) k)
def second (r : Entry) := grid (X r) (fun n k => extend M (F r n 2) k - extend M (G r n) k)
def third (r : Entry) := grid (X r) (fun n k =>
  extend (Z r) (G r n) k - extend M (A r n) k - extend (Z r) (F r n 2) k)

def test (r : Entry) (i : Node) := certify (zeroth r i) (first r i)
  (second r i) (third r i) (ordinary r 3 i) (ordinary r 4 i)

def check (r : Entry) := decide (∀ i : Node, test r i = true)

noncomputable section

def multiple (z : ℝ) := 100000000*100000000*scale z

theorem M_value (u : ℝ) : M.value u = 100000000 := by
  simp only [M,Pair.value,join,Int.cast_ofNat]
  ring

theorem X_value (r : Entry) (u : ℝ) : (X r).value u = 100000000*r.x u := by
  simp only [X,Pair.value,join,Entry.x,axis,Geometry.coord,Int.cast_natCast]
  ring

theorem Z_value (r : Entry) (v : ℝ) : (Z r).value v = 100000000*r.z v := by
  simp only [Z,Pair.value,join,Entry.z,axis,Geometry.coord,Int.cast_natCast]
  ring

theorem grid_eval (u v : ℝ) (c : Pair) (p : ℕ → Row) :
    Limit.eval (Limit.weight u v) (grid c p) =
    c.value u*join u (rowValue v (p 0)) (rowValue v (p 2)) := grid_value u v c p

theorem ordinary_eval (r : Entry) (i : ℕ) (u v : ℝ) :
    Limit.eval (Limit.weight u v) (ordinary r i) = multiple (r.z v)*r.atParam u v i := by
  simp only [ordinary,grid_eval,extend_value,M_value,F_eval,parameters,multiple,join]
  ring

structure Exact (r : Entry) (v : ℝ) : Prop where
  a0 : Fifth.eval v (A r 0) = scale (r.z v)*edge12 r 0 v
  a2 : Fifth.eval v (A r 2) = scale (r.z v)*edge12 r 2 v
  g0 : Fifth.eval v (G r 0) = scale (r.z v)*edge r 0 v
  g2 : Fifth.eval v (G r 2) = scale (r.z v)*edge r 2 v

variable {r : Entry} {v : ℝ}

theorem Exact.make (h : twoRows r = true) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) : Exact r v := by
  simp only [twoRows,rowOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨A_eval h.1.1.1 h.1.1.2 hv hz ht,A_eval h.2.1.1 h.2.1.2 hv hz ht,
    G_eval h.1.1.1 h.1.1.2 hv hz ht,G_eval h.2.1.1 h.2.1.2 hv hz ht⟩

theorem Exact.zeroth (h : Exact r v) (u : ℝ) :
    Limit.eval (Limit.weight u v) (Limit.zeroth r) =
      multiple (r.z v)*(r.freeAtom u v).D 1 5 := by
  simp only [Limit.zeroth,grid_eval,extend_value,M_value,h.g0,h.g2,entry_edge,multiple,join]
  ring

theorem Exact.first (h : Exact r v) (u : ℝ) :
    Limit.eval (Limit.weight u v) (Limit.first r) =
      multiple (r.z v)*((r.freeAtom u v).D 1 2-r.z v*(r.freeAtom u v).D 1 5) := by
  simp only [Limit.first,grid_eval,row_sub,extend_value,M_value,Z_value,h.g0,h.g2,h.a0,h.a2,
    entry_edge,entry_edge12,multiple,join]
  ring

theorem Exact.second (h : Exact r v) (u : ℝ) :
    Limit.eval (Limit.weight u v) (Limit.second r) =
      multiple (r.z v)*(r.x u*(r.atParam u v 2-(r.freeAtom u v).D 1 5)) := by
  simp only [Limit.second,grid_eval,row_sub,extend_value,M_value,X_value,h.g0,h.g2,F_eval,
    entry_edge,parameters,multiple,join]
  ring

theorem Exact.third (h : Exact r v) (u : ℝ) :
    Limit.eval (Limit.weight u v) (Limit.third r) =
      multiple (r.z v)*(r.x u*(r.z v*(r.freeAtom u v).D 1 5-(r.freeAtom u v).D 1 2-
        r.z v*r.atParam u v 2)) := by
  simp only [Limit.third,grid_eval,row_sub,extend_value,M_value,X_value,Z_value,h.g0,h.g2,
    h.a0,h.a2,F_eval,entry_edge,entry_edge12,parameters,multiple,join]
  ring

theorem ceiling (hc : check r = true) (hm : twoRows r = true)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ r.x u) (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    Boxes.ceiling (r.x u) (r.z v) ((r.freeAtom u v).D 1 2) (r.atParam u v 2)
      ((r.freeAtom u v).D 1 5) ^ 2 ≤ r.atParam u v 4 * r.atParam u v 3 := by
  rw [check,decide_eq_true_eq] at hc
  have h := Exact.make hm hv hz ht
  have hb := Limit.apply (a := zeroth r) (b := first r) (c := second r) (d := third r)
    (l := ordinary r 3) (k := ordinary r 4) (weight_nonnegative hu hv) (weight_positive hu hv) hc
  rw [h.zeroth,h.first,h.second,h.third,ordinary_eval,ordinary_eval] at hb
  have hn := scale_pos hz ht
  exact Limit.unscale hx (by unfold multiple; positivity) hb

end
end CQC.Cover.Boxes.Recorded.Limit
