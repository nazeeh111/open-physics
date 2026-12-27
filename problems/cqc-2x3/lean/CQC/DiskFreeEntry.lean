import CQC.DiskFrame
import CQC.LastTests
import CQC.TileLeaves

/-! The varying first-order entry of the unrestricted comparison.
Multiplication by 1-z² clears both spectral denominators at once.
A single bilinear patch on either side then suffices. -/
namespace CQC.Cover.Boxes.Recorded.Sweep
open CQC.Cover.Grid CQC.Cover.MomentBlock.Corner Fifth

def sideValue (r : Entry) (X Y : J) (b : Bool) : J :=
  patch X Y (fun i => I.rat (subtotal12 r i b) 100000000000000000000000000000000) 0

def entryValue (r : Entry) (X Y z : J) :=
  (J.point unit-z)*sideValue r X Y true+(J.point unit+z)*sideValue r X Y false

noncomputable section

def factor (z : ℝ) := 1-z^2

theorem factor_pos {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) : 0 < factor z := by
  unfold factor
  nlinarith only [ht,hz]

def partialValue (r : Entry) (b : Bool) (i : ℕ) (v : ℝ) :=
  join v (subtotal12 r i b) (subtotal12 r (i+1) b) /
    100000000000000000000000000000000

variable {X Y : J} {w : Point} {u v : ℝ} {r : Entry}

private theorem point_value (k : ℤ) :
    (I.rat k 100000000000000000000000000000000).Has
    ((k:ℝ)/100000000000000000000000000000000) := by
  simpa only [Int.cast_ofNat] using I.exact_rat k
    (b := 100000000000000000000000000000000) (by decide)

theorem side_value (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v) (r : Entry) (b : Bool) :
    (sideValue r X Y b).Has w (join u (partialValue r b 0 v) (partialValue r b 2 v)) := by
  have h := bilinear_ok hw hu hv (point_value (subtotal12 r 0 b))
    (point_value (subtotal12 r 1 b)) (point_value (subtotal12 r 2 b))
    (point_value (subtotal12 r 3 b))
  rw [interpolate_join] at h
  unfold partialValue
  norm_num only [Nat.reduceAdd]
  have eq (a d : ℝ) :
      join v a d/100000000000000000000000000000000 =
      join v (a/100000000000000000000000000000000) (d/100000000000000000000000000000000) := by
    unfold join
    ring
  rw [eq,eq]
  exact h

theorem cancel_value {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) (a b : ℝ) :
    factor z*((a/Fifth.pos z+b/Fifth.neg z)/(100000000000*10000000000000)) =
      (1-z)*(a/100000000000000000000000000000000)+
      (1+z)*(b/100000000000000000000000000000000) := by
  have hp := pos_gt hz
  have hm := neg_gt ht
  field_simp
  unfold factor Fifth.pos Fifth.neg
  ring

theorem edge_value {n : ℕ} (hl : located r n) (hr : located r (n+1)) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    factor (r.z v)*edge12 r n v =
     (1-r.z v)*partialValue r true n v+(1+r.z v)*partialValue r false n v := by
  rw [edge_formula12 hl hr hv]
  exact cancel_value hz ht _ _

theorem entry_value {z : J} (hw : w.Inside) (hu : X.Has w u) (hv : Y.Has w v)
    (h : z.Has w (r.z v)) (htest : twoRows r = true) (h₀ : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    (entryValue r X Y z).Has w (factor (r.z v)*(r.freeAtom u v).D 1 2) := by
  simp only [twoRows,rowOK,Bool.and_eq_true,decide_eq_true_eq] at htest
  have l := edge_value htest.1.1.1 htest.1.1.2 h₀ hz ht
  have t := edge_value htest.2.1.1 htest.2.1.2 h₀ hz ht
  have one : (J.point unit).Has w 1 := by simpa only [val_unit] using J.exact_point unit w
  have e : factor (r.z v)*(r.freeAtom u v).D 1 2 =
      (1-r.z v)*join u (partialValue r true 0 v) (partialValue r true 2 v)+
      (1+r.z v)*join u (partialValue r false 0 v) (partialValue r false 2 v) := by
    rw [entry_edge12]
    unfold join
    linear_combination (1-u)*l+u*t
  rw [e]
  exact ((one.sub h).mul hw (side_value hw hu hv r true)).add
    ((one.add h).mul hw (side_value hw hu hv r false))

end
end CQC.Cover.Boxes.Recorded.Sweep
