import CQC.HiddenRatio
import CQC.HiddenSupport

/-! Lower estimates on the difference of radial functions and
the global minimum correction on a rectangle. -/

open Set CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def rad2 (p b : ℝ) := p+(1-p)*b

theorem rad2_mono {p P b B : ℝ} (hp : p ≤ P) (hp' : P ≤ 1)
    (hb : b ≤ B) (hb' : B ≤ 1) : rad2 p b ≤ rad2 P B := by
  unfold rad2
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (hb.trans hb')),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hp')]

theorem rad2_ge {p b : ℝ} (hp : 0 ≤ p) (hb : b ≤ 1) : b ≤ rad2 p b := by
  unfold rad2
  linarith only [mul_nonneg hp (sub_nonneg.mpr hb)]

theorem rad2_lt {p b : ℝ} (hp : p < 1) (hb : b < 1) : rad2 p b < 1 := by
  unfold rad2
  linarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hb)]

theorem rad2_le {p b : ℝ} (hp : p ≤ 1) (hb : b ≤ 1) : rad2 p b ≤ 1 := by
  unfold rad2
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb)]

theorem radial_drop {p a b : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (ha : 0 ≤ a)
    (h : a ≤ b) (hb : b < 1) :
    f (rad2 p a) - f a ≤ f (rad2 p b) - f b := by
  rcases h.eq_or_lt with e|h
  · rw [e]
  let F := fun t : ℝ => f (rad2 p t) - f t
  let L := fun t : ℝ => (D (rad2 p t)-D t)/(1-t)
  have hq : ContinuousOn F (Icc a b) := by
    intro t ht
    have hu := ht.2.trans_lt hb
    have hl := ha.trans ht.1
    have hg := cont_f (hl.trans (rad2_ge hp hu.le)) (rad2_lt hp' hu)
    exact ((hg.comp (f := rad2 p) (by unfold rad2; fun_prop)).sub
      (cont_f hl hu)).continuousWithinAt
  have hr : ∀ t ∈ Ioo a b, HasDerivAt F (L t) t := by
    intro t ht
    have hu := ht.2.trans hb
    have hl := ha.trans_lt ht.1
    have hs := hl.trans_le (rad2_ge hp hu.le)
    have hv := rad2_lt hp' hu
    have hd : HasDerivAt (rad2 p) (1-p) t := by
      apply (((hasDerivAt_id' t).const_mul (1-p)).const_add p).congr_deriv
      ring
    apply (((deriv_f hs hv).comp t hd).sub (deriv_f hl hu)).congr_deriv
    have h₁ := sub_pos.mpr hu
    have h₂ := sub_pos.mpr hv
    unfold L
    field_simp
    unfold rad2
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F L h hq hr
  have hu := ht.2.trans hb
  have hv : D t ≤ D (rad2 p t) := by
    rcases (rad2_ge hp hu.le).eq_or_lt with hl|hl
    · exact (congrArg D hl).le
    exact (D_strict (ha.trans_lt ht.1) hl (rad2_lt hp' hu)).le
  have hp₀ : 0 ≤ L t := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hu).le
  rw [he,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hp₀
  exact sub_nonneg.mp hp₀

theorem secant {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (ht : t < 1) :
    (f s-1)/s ≤ (f t-1)/t := by
  rcases h.eq_or_lt with he|h
  · rw [he]
  have hs' := h.trans ht
  obtain ⟨a,ha,ha'⟩ := exists_hasDerivAt_eq_slope f fp hs
    (fun r hr => (cont_f hr.1 (hr.2.trans_lt hs')).continuousWithinAt)
    (fun r hr => deriv_f hr.1 (hr.2.trans hs'))
  obtain ⟨b,hb,hb'⟩ := exists_hasDerivAt_eq_slope f fp h
    (fun r hr => (cont_f (hs.trans_le hr.1).le (hr.2.trans_lt ht)).continuousWithinAt)
    (fun r hr => deriv_f (hs.trans hr.1) (hr.2.trans ht))
  have hw := fp_le ha.1 (ha.2.trans hb.1).le (hb.2.trans ht)
  rw [ha',hb',show f 0 = 1 by norm_num [f,H],sub_zero,div_le_div_iff₀ hs
    (sub_pos.mpr h)] at hw
  rw [div_le_div_iff₀ hs (hs.trans h)]
  linarith only [hw]

def mFloor (p b : ℝ) :=
  max (fL (rad2 p b)-cb*fU b) ((1-cb)*fL (rad2 p b)+cb*(fL p-1))

theorem floor_lower {p P b B c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ P)
    (hP : P < 1) (hb : 0 ≤ b) (hb' : b ≤ B) (hB : B < 1) (hc : c ≤ cb) :
    mFloor p b ≤ f (rad2 P B)-c*f B := by
  have ht := hp'.trans_lt hP
  have hu := hb'.trans_lt hB
  have hl := hb.trans (rad2_ge hp hu.le)
  have hk := rad2_lt ht hu
  have fw : fL (rad2 p b) ≤ f (rad2 p b) := (f_bounds hl hk).1
  have fy : fL p ≤ f p := (f_bounds hp ht).1
  have fz : f b ≤ fU b := (f_bounds hb hu).2
  have h₀ : f 0 = 1 := by norm_num [f,H]
  have hz : 0 ≤ f B := by
    have ha := f_mono le_rfl (hb.trans hb') hB
    linarith only [h₀,ha]
  have hs := radial_drop hp ht hb hb' hB
  have hm := f_mono (hb.trans (rad2_ge hp hu.le))
    (rad2_mono le_rfl ht.le hb' hB.le) (rad2_lt ht hB)
  have hq := f_mono ((hb.trans hb').trans (rad2_ge hp hB.le))
    (rad2_mono hp' hP.le le_rfl hB.le) (rad2_lt hP hB)
  have h₁ := ca_pos.trans_le ca_le_cb
  have h₂ := sub_pos.mpr cb_lt
  have h₃ : mFloor p b ≤ f (rad2 p b)-cb*f b := by
    apply max_le
    · exact sub_le_sub fw (mul_le_mul_of_nonneg_left fz h₁.le)
    · have hu' := radial_drop hp ht le_rfl hb hu
      rw [h₀,show rad2 p 0 = p by simp [rad2]] at hu'
      linarith only [mul_le_mul_of_nonneg_left fw h₂.le,
        mul_le_mul_of_nonneg_left fy h₁.le,mul_le_mul_of_nonneg_left hu' h₁.le]
  linarith only [h₃,hq,mul_le_mul_of_nonneg_left hm h₂.le,
    mul_le_mul_of_nonneg_left hs h₁.le,mul_le_mul_of_nonneg_right hc hz]

end CQC.Hidden
