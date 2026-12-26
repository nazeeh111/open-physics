import CQC.CoverSurface

/-! An explicit inward competitor rules out a contact at a single-coordinate pole.
Its transverse component is proportional to the loss in height. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

open CQC.MomentLift

theorem axis_upper {s t : ℝ} (h : 1/4 ≤ s) (ht : 0 < t) (hd : s+t^2 ≤ 1) :
    H s ≤ 4/t := by
  have hs : 0 < s := by linarith
  have hs1 : s < 1 := by nlinarith
  let r := Real.sqrt s
  have hr : 1/2 ≤ r := by unfold r;nlinarith [Real.sq_sqrt hs.le,Real.sqrt_nonneg s]
  obtain ⟨hr0,hr1⟩ := root_range hs hs1
  have ha : 0 < 1+r := by unfold r;positivity
  have hb : 0 < 1-r := sub_pos.mpr hr1
  have eq : A r = Real.log (Real.sqrt ((1+r)/(1-r))) := by
    rw [Real.log_sqrt (div_pos ha hb).le, Real.log_div ha.ne' hb.ne']
    rfl
  have bd : (1+r)/(1-r) ≤ (2/t)^2 := by
    rw [div_pow,div_le_div_iff₀ hb (by positivity)]
    have h1 : t^2 ≤ (1-r)*(1+r) := by
      have e : r^2 = s := Real.sq_sqrt hs.le
      linarith only [hd,e]
    have h2 : (1+r)^2 ≤ 4 := by nlinarith only [ha,hb]
    linarith only [mul_le_mul_of_nonneg_left h1 ha.le,mul_le_mul_of_nonneg_right h2 hb.le]
  have h3 : Real.sqrt ((1+r)/(1-r)) ≤ 2/t := Real.sqrt_le_iff.mpr ⟨by positivity,bd⟩
  have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos ha hb))
  change A r/r ≤ _
  rw [eq,div_le_iff₀ (show 0 < r from hr0)]
  have h5 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4/t by positivity)
  rw [show 4/t*(1/2)=2/t by ring] at h5
  linarith only [h3,h4,h5]

theorem axis_competitor {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ x z, x^2+z^2 ≤ 1 ∧ surface x z - p*x - q*z < -q := by
  let L := 4*q/p
  have hL : 0 < L := by unfold L;positivity
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < min (1/2) (min (p/(8*L)) (1/(1+L))) by
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  obtain ⟨hu,h1,h2⟩ := (lt_min_iff.mp ht').imp_right lt_min_iff.mp
  rw [lt_div_iff₀ (by positivity)] at h1 h2
  let x := L*t^2
  let z := 1-t^2
  have hx : 0 < x := by unfold x;positivity
  have hz : 1/2 < z := by unfold z;nlinarith
  have hm : (L^2+1)*t^2 < 1 := by
    have e := (sq_lt_sq₀ (by positivity) zero_le_one).mpr h2
    nlinarith only [e,mul_pos hL (sq_pos_of_pos ht)]
  have hd : x^2+z^2+t^2 ≤ 1 := by
    unfold x z
    linarith only [mul_lt_mul_of_pos_right hm (sq_pos_of_pos ht)]
  have m (u : ℝ) (h : u ∈ Ioo 0 x) :
      1/4 ≤ u^2+z^2 ∧ u^2+z^2+t^2 ≤ 1 := by
    refine ⟨by nlinarith [sq_nonneg u],?_⟩
    nlinarith only [hd,h.1,h.2]
  obtain ⟨u,h,he⟩ := exists_hasDerivAt_eq_slope (fun v => surface v z)
    (fun v => slope (v^2+z^2) v) hx
    ((continuous_surface.comp (continuous_id'.prodMk continuous_const)).continuousOn)
    (fun v hv => surface_partial ((by norm_num : (0:ℝ) < 1/4).trans_le (m v hv).1)
      (by linarith only [(m v hv).2,sq_pos_of_pos ht]))
  have ha : u < 1 := by nlinarith only [(m u h).2,sq_nonneg z,sq_pos_of_pos ht]
  have hb := mul_le_mul_of_nonneg_left (axis_upper (m u h).1 ht (m u h).2) h.1.le
  have hc : x*(4/t) < p/2 := by
    unfold x
    rw [← mul_div_assoc, div_lt_div_iff₀ ht (by norm_num : (0:ℝ)<2)]
    linarith only [mul_lt_mul_of_pos_right h1 ht]
  have hle := hb.trans_lt ((mul_lt_mul_of_pos_right h.2 (by positivity : 0 < 4/t)).trans hc)
  have hs : slope (u^2+z^2) u < p/2 := by
    unfold slope
    linarith only [hle,h.1,A_gt h.1 ha]
  rw [surface_x0,sub_zero,sub_zero] at he
  change slope (u^2+z^2) u = surface x z / x at he
  rw [he,div_lt_iff₀ hx] at hs
  have e : p*x = 4*q*t^2 := by unfold x L; field_simp
  refine ⟨x,z,by linarith only [hd,sq_nonneg t],?_⟩
  unfold z at hs ⊢
  linarith only [hs,e,mul_pos hq (sq_pos_of_pos ht)]

theorem Low.first_pos {p q a b : ℝ} (h : Low p q a b)
    (hp : 0 < p) (hq : p < q) : 0 < a := by
  rcases (h.ordered hp hq).1.eq_or_lt with he|he
  · subst a
    have hb : b ≤ 1 := by nlinarith [h.1]
    obtain ⟨x,z,hd,he⟩ := axis_competitor hp (hp.trans hq)
    have ht := h.2 x z hd
    rw [surface_x0] at ht
    linarith only [he,ht,mul_le_mul_of_nonneg_left hb (hp.trans hq).le]
  exact he

end CQC.Cover.Support
