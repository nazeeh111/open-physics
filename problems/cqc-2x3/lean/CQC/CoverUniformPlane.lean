import CQC.CoverSupport
import CQC.CoverAlong

/-! Moving the supporting plane supplies a uniform quadratic remainder. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

theorem corner_depth {s r : ℝ} (hs : 0 < s) (hd : s < 1)
    (hr : 0 < r) (hr' : r^2 ≤ s) :
    (1-r/Log.atanh r)/s ≤ depth s := by
  have h1 : Real.sqrt s < 1 := (root_range hs hd).2
  have h2 : r ≤ Real.sqrt s := Real.le_sqrt_of_sq_le hr'
  simp only [depth,H,one_div,inv_div]
  exact div_le_div_of_nonneg_right (k_mono hr h2 h1) hs.le

def crossed (x z a b : ℝ) := z^2*a^2+x^2*b^2

theorem crossed_scale {x z u v : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hu : 99/100*x ≤ u) (hv : 99/100*z ≤ v) (a b : ℝ) :
    (99/100)^2 * crossed x z a b ≤ crossed u v a b := by
  unfold crossed
  rw [mul_add, ← mul_assoc,← mul_assoc _ (x^2), ← mul_pow _ z,← mul_pow _ x]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hv 2) (sq_nonneg a))
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg b))

theorem moved_form {s t x z u v r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hu : 99/100*x ≤ u) (hv : 99/100*z ≤ v)
    (hs : 0 < s) (hs' : s ≤ u^2+v^2) (hd : u^2+v^2 < 1)
    (ht : 0 < t) (hr : r ≤ 1/100000000)
    (hk : 2/100000000000000 ≤ t*(depth s-1/2)) (a b : ℝ) :
    2/100000000000000 * crossed x z a b ≤ t*((1-r)*form u v a b) := by
  have h1 := depth_mono hs hs' hd
  have hs0 : 1/2 < depth s := by
    by_contra! e
    linarith only [hk,mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr e)]
  have hvd : 1/2 < depth (u^2+v^2) := hs0.trans_le h1
  have ht' : 4/100000000000000 ≤ t*(2*depth (u^2+v^2)-1) := by
    linarith only [hk,mul_le_mul_of_nonneg_left h1 ht.le]
  have hc : 0 ≤ crossed x z a b := by unfold crossed;positivity
  have hp : 0 ≤ crossed u v a b := by unfold crossed;positivity
  have hi : 99/100 ≤ 1-r := by linarith only [hr]
  have ha := strong_form (hs.trans_le hs') hd hvd.le a b
  calc
    _ ≤ (99/100)*((4/100000000000000)*((99/100)^2*crossed x z a b)) := by
      linarith only [hc]
    _ ≤ (99/100)*((4/100000000000000)*crossed u v a b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (crossed_scale hx hz hu hv a b) (by norm_num)) (by norm_num)
    _ ≤ (1-r)*((t*(2*depth (u^2+v^2)-1))*crossed u v a b) :=
      mul_le_mul hi (mul_le_mul_of_nonneg_right ht' hp) (by positivity) (by linarith only [hi])
    _ = t*((1-r)*((2*depth (u^2+v^2)-1)*crossed u v a b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha (by linarith only [hi])) ht.le

theorem quantitative_support {a b x z : ℝ}
    (h : Margin.margin a b) (hx : a ≤ x) (hz : b ≤ z) (hd : x^2+z^2 < 1)
    (u v : ℝ) (huv : u^2+v^2 ≤ 1) :
    affine u v x z + 2/100000000000000 * crossed x z (u-x) (v-z) ≤ surface u v := by
  obtain ⟨ha,hb,t,r,ht,ht',hc,hc',hs,hp,hr,hr',_,hm⟩ := h
  let s := (a-2*t)^2 + (b-2*t)^2
  have h0 : 0 < s := by unfold s;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg _)
  have hm' : 2/100000000000000 ≤ t*(depth s-1/2) :=
    hm.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (corner_depth h0 hs hr hr') _) ht.le)
  have hx' : 1/200 < x := ha.trans_le hx
  have hz' : 1/200 < z := (ha.trans hb).trans_le hz
  have hx0 : 0 < x := by linarith only [hx']
  have hz0 : 0 < z := by linarith only [hz']
  let X (w : ℝ) := segment x u w
  let Z (w : ℝ) := segment z v w
  have ix (w : ℝ) (hw : w ∈ Icc (0:ℝ) t) :
      a-2*t ≤ X w ∧ 99/100*x ≤ X w := by
    obtain ⟨h1,h2⟩ := segment_range hx' (by nlinarith [sq_nonneg z])
      (by nlinarith only [huv,sq_nonneg v] : -1 ≤ u) hw.1 hw.2 ht'
    exact ⟨(sub_le_sub_right hx _).trans h1,h2⟩
  have iz (w : ℝ) (hw : w ∈ Icc (0:ℝ) t) :
      b-2*t ≤ Z w ∧ 99/100*z ≤ Z w := by
    obtain ⟨h1,h2⟩ := segment_range hz' (by nlinarith [sq_nonneg x])
      (by nlinarith only [huv,sq_nonneg u] : -1 ≤ v) hw.1 hw.2 ht'
    exact ⟨(sub_le_sub_right hz _).trans h1,h2⟩
  have disk (w : ℝ) (hw : w ∈ Icc (0:ℝ) t) : X w ^ 2 + Z w ^ 2 < 1 :=
    segment_inside hd huv hw.1 (by linarith only [hw.2,ht'])
  let F (w : ℝ) := affine u v (X w) (Z w)
  let d (w : ℝ) := (1-w)*form (X w) (Z w) (u-x) (v-z)
  have slopeF (w : ℝ) (hw : w ∈ Icc (0:ℝ) t) : HasDerivAt F (d w) w :=
    tangent_segment (hc.trans_le (ix w hw).1) ((hc.trans hc').trans_le (iz w hw).1) (disk w hw)
  obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope F d ht
    (fun y hy => (slopeF y hy).continuousAt.continuousWithinAt)
    (fun y hy => slopeF y (Ioo_subset_Icc_self hy))
  have hw' := Ioo_subset_Icc_self hw
  have hs' : s ≤ X w ^ 2 + Z w ^ 2 :=
    add_le_add (pow_le_pow_left₀ hc.le (ix w hw').1 2)
      (pow_le_pow_left₀ (hc.trans hc').le (iz w hw').1 2)
  have hq : 2/100000000000000 * crossed x z (u-x) (v-z) ≤ t * d w :=
    moved_form hx0.le hz0.le (ix w hw').2 (iz w hw').2 h0 hs' (disk w hw') ht
      (hw.2.le.trans ht') hm' _ _
  rw [e,sub_zero,mul_div_cancel₀ _ ht.ne'] at hq
  have hj : F 0 = affine u v x z := by simp [F,X,Z,segment]
  rw [hj] at hq
  have tt : t ∈ Icc (0:ℝ) t := right_mem_Icc.mpr ht.le
  have ht1 := Plane.supporting_region hc.le (hc.trans hc').le (ix t tt).1 (iz t tt).1
    (disk t tt) hp
  have hf : F t ≤ surface u v := supports (hc.trans_le (ix t tt).1)
    ((hc.trans hc').trans_le (iz t tt).1) (disk t tt) ht1 u v huv
  linarith only [hq,hf]

end CQC.Cover.Support
