import CQC.FifthRow
import CQC.FifthEdge

/-! Evaluation of the six scaled controls. No ratio of
determinants is used. Common multiplication of an entire moment
matrix by a positive scalar preserves the quadratic inequalities. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Fifth
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner

def norm (z : ℝ) := 2370000000000000*100000000000*(pos z)^2*(neg z)^2

theorem norm_gt {z : ℝ} (h : 0 ≤ z) (hz : z < 1) : 0 < norm z := by
  have ha := pos_gt h
  have hb := neg_gt hz
  unfold norm
  positivity

theorem input_value (r : Entry) (n i : ℕ) (v : ℝ) :
    (inputs r n i).value v = 100000000000*edgeParams r n v i := by
  dsimp only [inputs,Pair.value,edgeParams,join]
  ring

theorem ordinary_value (r : Entry) (n i : ℕ) (v : ℝ) :
    eval v (fun k => values r n k i) = norm (r.z v)*edgeParams r n v i := by
  unfold values
  rw [eval_scale,product_eval,plus_value,minus_value,input_value,Int.cast_ofNat,norm]
  ring

theorem scalar_value (p q x a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    300*(p*b^2+q*a^2) - 790000000000000*(100000000000*x*a^2*b^2) =
    (2370000000000000*100000000000*a^2*b^2)*
      (((p/a^2+q/b^2)/(100000000000*10000000000000))/(79/100)-x/3) := by
  field_simp
  ring

variable {r : Entry} {n : ℕ} {v : ℝ}

theorem odd_value (hl : located r n) (hr : located r (n+1))
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    eval v (special r n) = norm (r.z v)*odd (edgeParams r n v) (edge r n v) := by
  unfold special
  rw [eval_sub,eval_scale,eval_add,eval_scale,product_eval,product_eval,product_eval,
      unit_value,minus_value,plus_value,input_value,odd,edge_formula hl hr hv,norm,Vertical.c]
  simp only [Int.cast_ofNat,one_pow,mul_one]
  exact scalar_value _ _ _ _ _ (pos_gt hz) (neg_gt ht)

theorem edge_raw (hc : rowOK r n = true) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    Raw (matrix (edgeParams r n v) (odd (edgeParams r n v) (edge r n v)) 0) := by
  rw [rowOK,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hc
  have hp := raw_divide (norm_gt hz ht) (controls_raw hc.2 hv)
  simp only [ordinary_value,odd_value hc.1.1 hc.1.2 hv hz ht,
    mul_div_cancel_left₀ _ (norm_gt hz ht).ne'] at hp
  exact hp

theorem first_moment (hc : twoRows r = true) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    Raw (firstMoment (r.atParam u v) (r.freeAtom u v)) := by
  rw [twoRows,Bool.and_eq_true] at hc
  rw [real_matrix,parameters,entry_edge]
  exact blend_raw (edge_raw hc.1 hv hz ht) (edge_raw hc.2 hv hz ht) hu

end CQC.Cover.Boxes.Recorded.Fifth
