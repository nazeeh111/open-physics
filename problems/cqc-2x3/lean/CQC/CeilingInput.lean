import CQC.CeilingLinear
import CQC.CeilingPivot
import CQC.FifthNormalize

/-! Polynomial inputs for the two varying matrix entries and
the three scalar parameters in the ceiling inequality. -/
namespace CQC.Cover.Boxes.Recorded.Limit
open Fifth CQC.Cover.MomentBlock.Corner

abbrev Vector := Fin 6 → ℤ

def sums12 (r : Entry) (n : ℕ) (b : Bool) : Pair :=
  ⟨subtotal12 r n b,subtotal12 r (n+1) b⟩

def A (r : Entry) (n : ℕ) : Vector := fun k =>
  linear (sums12 r n true) (minus r) (plus r) k +
  linear (sums12 r n false) (plus r) (minus r) k

def G (r : Entry) (n : ℕ) : Vector := fun k =>
  product (sums r n true) (minus r) unitPair k +
  product (sums r n false) (plus r) unitPair k

def F (r : Entry) (n i : ℕ) : Vector :=
  fun k => 10000000000000*product (inputs r n i) (plus r) (minus r) k

noncomputable section

def scale (z : ℝ) :=
  100000000000*10000000000000 * pos z ^ 2 * neg z ^ 2

theorem scale_pos {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) : 0 < scale z := by
  have hp := pos_gt hz
  have hn := neg_gt ht
  unfold scale
  positivity

theorem factor_a (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    a*q^2*p+b*p^2*q =
      100000000000*10000000000000*p^2*q^2*((a/p+b/q)/(100000000000*10000000000000)) := by
  field_simp
  ring

theorem factor_g (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    a*q^2+b*p^2 =
      100000000000*10000000000000*p^2*q^2*((a/p^2+b/q^2)/(100000000000*10000000000000)) := by
  field_simp
  ring

variable {r : Entry} {n : ℕ} {v : ℝ}

theorem A_eval (hl : located r n) (hr : located r (n+1)) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    Fifth.eval v (A r n) = scale (r.z v)*edge12 r n v := by
  unfold A
  rw [Fifth.eval_add,linear_value,linear_value,minus_value,plus_value,
    edge_formula12 hl hr hv,scale]
  exact factor_a _ _ _ _ (pos_gt hz) (neg_gt ht)

theorem G_eval (hl : located r n) (hr : located r (n+1)) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    Fifth.eval v (G r n) = scale (r.z v)*edge r n v := by
  unfold G
  rw [Fifth.eval_add,product_eval,product_eval,minus_value,plus_value,unit_value,
    one_pow,mul_one,mul_one,edge_formula hl hr hv,scale]
  exact factor_g _ _ _ _ (pos_gt hz) (neg_gt ht)

theorem F_eval (r : Entry) (n i : ℕ) (v : ℝ) :
    Fifth.eval v (F r n i) = scale (r.z v)*edgeParams r n v i := by
  unfold F
  rw [Fifth.eval_scale,product_eval,minus_value,plus_value,input_value,Int.cast_ofNat,scale]
  ring

end
end CQC.Cover.Boxes.Recorded.Limit
